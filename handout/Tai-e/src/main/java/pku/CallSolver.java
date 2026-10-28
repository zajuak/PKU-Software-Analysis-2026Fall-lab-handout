package pku;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;

final class CallSolver {
    private static final int CONTEXT_LENGTH = 3;
    private record MethodContext(JMethod method, List<Invoke> callSites) { }

    static final class MethodState {
        private final MethodContext context;
        private final SignFact entry = new SignFact();
        private final Set<MethodState> callers = new HashSet<>();
        private Map<Stmt, SignFact> in = Map.of();
        private SignValue returnSign = SignValue.BOTTOM;
        private boolean returnsNormally;

        private MethodState(MethodContext context) {
            this.context = context;
        }

        IR ir() {
            return context.method().getIR();
        }

        SignFact entry() {
            return entry;
        }

        Map<Stmt, SignFact> in() {
            return in;
        }
    }

    private final Map<MethodContext, MethodState> methods = new HashMap<>();
    private final ArrayDeque<MethodState> worklist = new ArrayDeque<>();
    private final Set<MethodState> queued = new HashSet<>();

    void initialize(JMethod mainMethod) {
        methods.clear();
        worklist.clear();
        queued.clear();

        var context = new MethodContext(mainMethod, List.of());
        var state = new MethodState(context);
        state.entry.markReachable();
        methods.put(context, state);
        enqueue(state);
    }

    boolean hasPending() {
        return !worklist.isEmpty();
    }

    MethodState next() {
        MethodState state = worklist.removeFirst();
        queued.remove(state);
        return state;
    }

    List<MethodState> states() {
        return List.copyOf(methods.values());
    }

    void completeAnalysis(MethodState state, Map<Stmt, SignFact> in) {
        state.in = in;
        if (updateReturnSummary(state)) {
            for (MethodState caller : state.callers) {
                enqueue(caller);
            }
        }
    }

    void transferCall(Invoke call, SignFact fact, MethodState caller) {
        if (!fact.isReachable() || isBenchmarkCall(call)) return;

        JMethod callee = call.getMethodRef().resolve();
        var callSites = new ArrayList<>(caller.context.callSites());
        callSites.add(call);
        if (callSites.size() > CONTEXT_LENGTH) callSites.remove(0);
        var context = new MethodContext(callee, List.copyOf(callSites));
        MethodState state = methods.computeIfAbsent(context, MethodState::new);
        state.callers.add(caller);

        SignFact entry = buildCalleeEntry(call, callee.getIR(), fact);
        if (state.entry.joinFrom(entry)) enqueue(state);

        // Reconsider this call when a normal return becomes known.
        if (!state.returnsNormally) {
            fact.markUnreachable();
        } else if (call.getResult() != null) {
            fact.update(call.getResult(), state.returnSign);
        }
    }

    static boolean isBenchmarkCall(Invoke call) {
        return call.getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark");
    }

    private void enqueue(MethodState state) {
        if (queued.add(state)) worklist.addLast(state);
    }

    private SignFact buildCalleeEntry(Invoke call, IR calleeIR, SignFact callerFact) {
        SignFact entry = new SignFact();
        if (!callerFact.isReachable()) {
            return entry;
        }

        entry.markReachable();
        var exp = call.getInvokeExp();
        for (int i = 0; i < exp.getArgCount(); i++) {
            Var argument = exp.getArg(i);
            Var parameter = calleeIR.getParam(i);
            SignValue sign = StmtSolver.operandSign(argument, callerFact);
            if (sign == SignValue.BOTTOM) {
                entry.markUnreachable();
                return entry;
            }
            entry.update(parameter, sign);
        }
        return entry;
    }

    private boolean updateReturnSummary(MethodState state) {
        SignValue returnSign = state.returnSign;
        boolean returnsNormally = state.returnsNormally;
        for (var stmt : state.ir()) {
            SignFact fact = state.in.get(stmt);
            if (fact == null || !fact.isReachable() || !(stmt instanceof Return ret)) continue;
            if (ret.getValue() == null) {
                returnsNormally = true;
            } else {
                SignValue sign = StmtSolver.operandSign(ret.getValue(), fact);
                if (sign != SignValue.BOTTOM) {
                    returnsNormally = true;
                    returnSign = returnSign.join(sign);
                }
            }
        }
        boolean changed = returnSign != state.returnSign || returnsNormally != state.returnsNormally;
        state.returnSign = returnSign;
        state.returnsNormally = returnsNormally;
        return changed;
    }
}
