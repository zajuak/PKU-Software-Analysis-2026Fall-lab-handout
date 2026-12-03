package pku;

import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.BooleanFormulaManager;
import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.SolverContext;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;

import pascal.taie.ir.IR;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.Nop;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
public class Executor {
    private static final int MAX_BACK_JUMPS = 64;
    private static final int MAX_CALL_DEPTH = 4;

    private final SolverContext context;
    private final IntegerFormulaManager integers;
    private final BooleanFormulaManager booleans;
    private final SymbolicEvaluator evaluator;

    // 按入口参数顺序保存，之后提取见证时使用。
    private final List<IntegerFormula> inputs = new ArrayList<>();

    private Executor(SolverContext context) {
        this.context = context;

        var formulas = context.getFormulaManager();
        this.integers = formulas.getIntegerFormulaManager();
        this.booleans = formulas.getBooleanFormulaManager();
        this.evaluator = new SymbolicEvaluator(context);
    }
    // 暂停的调用者。环境快照不可修改，可安全地在分支间共享。
    private record Frame(IR ir, int returnPc, Map<Var, IntegerFormula> env, Var result) {
        Frame {
            env = Map.copyOf(env);
        }
    }

    private record State(IR ir, int pc, Map<Var, IntegerFormula> env, BooleanFormula path, Set<Integer> seen, int backJumps, List<Frame> callers) {
        State {
            callers = List.copyOf(callers);
        }

        State advance() {
            return new State(ir, pc + 1, env, path, seen, backJumps, callers);
        }
    }
    private State initialize(IR entry) {
        Map<Var, IntegerFormula> env = new HashMap<>();
        BooleanFormula path = booleans.makeTrue();

        inputs.clear();

        for (int i = 0; i < entry.getParams().size(); i++) {
            Var parameter = entry.getParam(i);
            IntegerFormula input = integers.makeVariable("entry_" + i);
            inputs.add(input);
            env.put(parameter, input);
            path = booleans.and(path,integers.greaterOrEquals(input, integers.makeNumber(-10000)),integers.lessOrEquals( input, integers.makeNumber(10000)));
        }

        return new State(entry, 0, env, path, new HashSet<>(), 0, List.of());
    }
    private boolean isSatisfiable(BooleanFormula path) throws SolverException, InterruptedException {
        try (var prover = context.newProverEnvironment()) {
            prover.addConstraint(path);
            return !prover.isUnsat();
        }
    }
    private void enqueue(ArrayDeque<State> worklist, State source, int nextPc, BooleanFormula nextPath) throws SolverException, InterruptedException {
        int backJumps = source.backJumps();

        // 回跳预算属于当前路径；超限时舍弃该后继，不模拟循环退出。
        if (nextPc <= source.pc()) {
            backJumps++;
            if (backJumps > MAX_BACK_JUMPS) {
                return;
            }
        }

        if (!isSatisfiable(nextPath)) {
            return;
        }

        worklist.addLast(new State(source.ir(), nextPc, new HashMap<>(source.env()), nextPath, new HashSet<>(source.seen()), backJumps, source.callers()));
    }

    private State enterCall(Invoke call, State state) {
        if (!call.isStatic()) {
            throw new UnsupportedOperationException("B1 only supports static calls: " + call);
        }

        if (state.callers().size() >= MAX_CALL_DEPTH) {
            return null;
        }

        var exp = call.getInvokeExp();
        IR callee = exp.getMethodRef().resolve().getIR();
        Map<Var, IntegerFormula> calleeEnv = new HashMap<>();

        // 实参在调用者环境中求值，被调用者使用独立的局部环境。
        for (int i = 0; i < exp.getArgs().size(); i++) {
            IntegerFormula argument = evaluator.eval(exp.getArg(i), state.env());
            calleeEnv.put(callee.getParam(i), argument);
        }

        List<Frame> callers = new ArrayList<>(state.callers());
        callers.add(new Frame(state.ir(), state.pc() + 1, state.env(), call.getResult()));

        return new State(callee, 0, calleeEnv, state.path(), state.seen(), state.backJumps(), callers);
    }

    private State resumeCaller(Return ret, State state) {
        List<Frame> callers = new ArrayList<>(state.callers());
        Frame caller = callers.remove(callers.size() - 1);
        Map<Var, IntegerFormula> callerEnv = new HashMap<>(caller.env());

        if (caller.result() != null) {
            if (ret.getValue() == null) {
                throw new IllegalStateException("Missing return value");
            }
            IntegerFormula value = evaluator.eval(ret.getValue(), state.env());
            callerEnv.put(caller.result(), value);
        }

        return new State( caller.ir(), caller.returnPc(), callerEnv, state.path(), state.seen(), state.backJumps(), callers);
    }

    private void recordWitnesses(State state, Map<Integer, String> witnesses)throws SolverException, InterruptedException {
        if (state.seen().isEmpty()) {
            return;
        }
        try (var prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
            prover.addConstraint(state.path());
            if (prover.isUnsat()) {
                return;
            }
            try (var model = prover.getModel()) {
                List<String> values = new ArrayList<>();
                for (IntegerFormula input : inputs) {
                    var value = model.evaluate(input);
                    if (value == null) {
                        throw new IllegalStateException("No model value for input: " + input);
                    }
                    values.add(value.toString());
                }
                String witness = String.join(" ", values);
                for (int id : state.seen()) {
                    witnesses.putIfAbsent(id, witness);
                }
            }
        }
    }
    public static Map<Integer, String> execute(IR entry, SolverContext context)throws SolverException, InterruptedException {

        return new Executor(context).run(entry);
    }

    private Map<Integer, String> run(IR entry) throws SolverException, InterruptedException {
        Map<Integer, String> witnesses = new HashMap<>();
        ArrayDeque<State> worklist = new ArrayDeque<>();
        worklist.addLast(initialize(entry));
        while (!worklist.isEmpty()) {
            State state = worklist.removeLast();
            var stmt = state.ir().getStmt(state.pc());

            if (stmt instanceof If branch) {
                BooleanFormula condition = evaluator.evalCondition(branch.getCondition(), state.env());
                enqueue(worklist, state, branch.getTarget().getIndex(), booleans.and(state.path(), condition));
                enqueue(worklist, state, state.pc() + 1, booleans.and( state.path(), booleans.not(condition)));
                continue;
            }

            if (stmt instanceof Goto jump) {
                enqueue(worklist, state, jump.getTarget().getIndex(), state.path());
                continue;
            }

            if (stmt instanceof Invoke call) {
                var exp = call.getInvokeExp();
                boolean isReach = exp.getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark") && exp.getMethodRef().getName().equals("reach");
                if (isReach) {
                    IntLiteral literal = (IntLiteral) exp.getArg(0).getConstValue();
                    state.seen().add(literal.getValue());
                    worklist.addLast(state.advance());
                } else {
                    State next = enterCall(call, state);
                    if (next != null) {
                        worklist.addLast(next);
                    }
                }
                continue;
            }

            if (stmt instanceof Return ret) {
                if (state.callers().isEmpty()) {
                    recordWitnesses(state, witnesses);
                } else {
                    worklist.addLast(resumeCaller(ret, state));
                }
                continue;
            }

            if (stmt instanceof AssignStmt<?, ?> assignment && assignment.getLValue() instanceof Var variable) {
                IntegerFormula value = evaluator.eval(assignment.getRValue(), state.env());
                state.env().put(variable, value);
                worklist.addLast(state.advance());
                continue;
            }

            if (stmt instanceof Nop) {
                worklist.addLast(state.advance());
                continue;
            }

            throw new UnsupportedOperationException("Unsupported statement: " + stmt);
        }

        return witnesses;
    }
}
