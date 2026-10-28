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

public final class TrivialSolver {
    private final CallSolver callSolver = new CallSolver();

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
            } else {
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
}
