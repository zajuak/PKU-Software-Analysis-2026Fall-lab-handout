package pku;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import pascal.taie.World;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.NewInstance;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.IntType;
import pku.PointerSolver.HeapObject;

public final class TrivialSolver {
    private final CallSolver callSolver = new CallSolver();

    private final PointerSolver pointerSolver;

    public TrivialSolver() {
        this(null);
    }

    TrivialSolver(PointerSolver pointerSolver) {
        this.pointerSolver = pointerSolver;
    }

    boolean sameResultAs(TrivialSolver other) {
        return callSolver.sameResultAs(other.callSolver);
    }
    public CourseResult solve() {
        callSolver.initialize(World.get().getMainMethod());
        while (callSolver.hasPending()) {
            var state = callSolver.next();
            var in = analyzeMethod(state.ir(), state.entry(), state);
            callSolver.completeAnalysis(state, in);
        }

        Map<Integer, SignValue> answers = new HashMap<>();
        for (var state : callSolver.states()) {
            for (var stmt : state.ir()) {
                SignFact fact = state.in().get(stmt);
                if (fact == null || !fact.isReachable()) continue;
                if (stmt instanceof Invoke call && CallSolver.isBenchmarkCall(call)
                        && call.getMethodRef().getName().equals("testSign")) {
                    var exp = call.getInvokeExp();
                    int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                    SignValue sign = StmtSolver.operandSign(exp.getArg(1), fact);
                    answers.merge(id, sign, SignValue::join);
                }
            }
        }
        var result = new CourseResult();
        for (var answer : answers.entrySet()) {
            result.sign(answer.getKey(), formatSign(answer.getValue()));
        }
        return result;
    }

    private Map<Stmt, SignFact> analyzeMethod(IR ir, SignFact entryFact, CallSolver.MethodState caller) {
        var config = AnalysisConfig.of(CFGBuilder.ID, "exception", null, "dump", false);
        var cfg = new CFGBuilder(config).analyze(ir);

        Map<Stmt, SignFact> in = new HashMap<>();
        Map<Stmt, SignFact> out = new HashMap<>();
        for (var stmt : cfg) {
            in.put(stmt, new SignFact());
            out.put(stmt, new SignFact());
        }

        var worklist = new ArrayDeque<Stmt>();
        Set<Stmt> queued = new HashSet<>();
        Set<Stmt> processed = new HashSet<>();
        worklist.addLast(cfg.getEntry());
        queued.add(cfg.getEntry());

        while (!worklist.isEmpty()) {
            Stmt stmt = worklist.removeFirst();
            queued.remove(stmt);

            SignFact newIn = new SignFact();
            if (stmt == cfg.getEntry()) {
                newIn.joinFrom(entryFact);
            }

            for (var edge : cfg.getInEdgesOf(stmt)) {
                SignFact edgeFact = StmtSolver.transferEdge(edge, out.get(edge.source()));
                newIn.joinFrom(edgeFact);
            }
            in.put(stmt, newIn);

            SignFact newOut = newIn.copy();
            if (stmt instanceof Invoke call) {
                callSolver.transferCall(call, newOut, caller);
            } else if (!transferHeap(stmt, newOut, caller.instance().context())){
                StmtSolver.transfer(stmt, newOut);
            }

            boolean firstVisit = processed.add(stmt);
            if (firstVisit || !newOut.equals(out.get(stmt))) {
                out.put(stmt, newOut);
                for (var succ : cfg.getSuccsOf(stmt)) {
                    if (queued.add(succ)) {
                        worklist.addLast(succ);
                    }
                }
            }
        }

        return in;
    }

    private String formatSign(SignValue sign) {
        return switch (sign) {
            case POSITIVE -> "+";
            case NEGATIVE -> "-";
            case ZERO -> "0";
            case NONE_NEGATIVE -> "+0";
            case NONE_POSITIVE -> "-0";
            case ANYTHING, BOTTOM -> "+-0";
        };
    }

    boolean isReachable(MethodInstance instance, Stmt stmt) {
        SignFact fact = callSolver.factBefore(instance, stmt);
        return fact != null && fact.isReachable();
    }

    SignValue signBefore(MethodInstance instance, Stmt stmt, Var variable) {
        SignFact fact = callSolver.factBefore(instance, stmt);
        if (fact == null || !fact.isReachable()) {
            return SignValue.BOTTOM;
        }
        return StmtSolver.operandSign(variable, fact);
    }

    //处理整数堆
    private boolean transferHeap(Stmt stmt, SignFact fact, AnalysisContext context) {
        if (!fact.isReachable())  return true;
        //分配普通对象初始化
        if (stmt instanceof New allocationStmt && allocationStmt.getRValue() instanceof NewInstance allocation) {
            HeapObject object = new HeapObject(allocationStmt, 0);
            fact.recordAllocation(object);
            boolean singleton = fact.isSingletonObject(object);

            for (JClass type = allocation.getType().getJClass(); type != null; type = type.getSuperClass()) {
                for (JField field : type.getDeclaredFields()) {
                    if (field.isStatic() || field.getType() != IntType.INT) continue;       
                    if (singleton) {
                        fact.updateField(object, field, SignValue.ZERO);
                    } 
                    else {
                        fact.joinField(object, field, SignValue.ZERO);
                    }
                }
            }
            return true;
        }       
        if (pointerSolver == null) {
            return false;
        }

        //写整数域 base.n = value
        if (stmt instanceof StoreField store && !store.isStatic() && store.getFieldRef().getType() == IntType.INT) {
            InstanceFieldAccess access = (InstanceFieldAccess) store.getFieldAccess();
            Set<HeapObject> owners = pointerSolver.pointsTo(context, access.getBase());
            JField field = store.getFieldRef().resolve();
            SignValue value = StmtSolver.operandSign(store.getRValue(), fact);

            for (HeapObject object : owners) {
                if (owners.size() == 1 && fact.isSingletonObject(object)) {
                    fact.updateField(object, field, value);
                } 
                else {
                    fact.joinField(object, field, value);
                }
            }
            return true;
        }
        // 读实例整数域：result = base.n。
        if (stmt instanceof LoadField load && !load.isStatic() && load.getFieldRef().getType() == IntType.INT) {
            InstanceFieldAccess access = (InstanceFieldAccess) load.getFieldAccess();
            JField field = load.getFieldRef().resolve();
            SignValue value = SignValue.BOTTOM;
            Set<HeapObject> owners = pointerSolver.pointsTo(context, access.getBase());
            for (HeapObject object : owners) {
                value = value.join(fact.getField(object, field));
            }
            fact.update(load.getLValue(), value);
            return true;
        }
        return false;
    }

}
