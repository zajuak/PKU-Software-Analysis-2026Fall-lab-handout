package pku;

import java.util.ArrayDeque;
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
import pascal.taie.language.type.ReferenceType;

final class CallSolver {
    static final class MethodState {
        private final MethodInstance context;
        private final SignFact entry = new SignFact();
        private final Set<MethodState> callers = new HashSet<>();
        private Map<Stmt, SignFact> in = Map.of();
        private SignValue returnSign = SignValue.BOTTOM;
        private boolean returnsNormally;
        private SignFact returnHeap = new SignFact();

        private MethodState(MethodInstance context) {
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

        MethodInstance instance() {
            return context;
        }
    }

    private final Map<MethodInstance, MethodState> methods = new HashMap<>();
    private final ArrayDeque<MethodState> worklist = new ArrayDeque<>();
    private final Set<MethodState> queued = new HashSet<>();
    private final CallTargetResolver callTargetResolver = new CallTargetResolver();

    void initialize(JMethod mainMethod) {
        methods.clear();
        worklist.clear();
        queued.clear();

        var context = new MethodInstance(mainMethod, AnalysisContext.EMPTY);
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

    boolean sameResultAs(CallSolver other) {
        if (!methods.keySet().equals(other.methods.keySet())) {
            return false;
        }
        for (var entry : methods.entrySet()) {
            MethodState left = entry.getValue();
            MethodState right = other.methods.get(entry.getKey());

            if (!left.entry.equals(right.entry)|| left.returnSign != right.returnSign || left.returnsNormally != right.returnsNormally || !left.returnHeap.equals(right.returnHeap)) {
                return false;
            }
            //比较IR语句状态
            for (Stmt stmt : entry.getKey().method().getIR()) {
                if (!java.util.Objects.equals(left.in.get(stmt), right.in.get(stmt))) {
                    return false;
                }
            }
        }
        return true;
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

        AnalysisContext calleeContext = caller.context.context().push(call);
        boolean returnsNormally = false;
        SignValue returnSign = SignValue.BOTTOM;
        SignFact returnHeap = new SignFact();
        returnHeap.markReachable();

        for (JMethod callee : callTargetResolver.resolve(call)) {
            MethodInstance instance = new MethodInstance(callee, calleeContext);
            MethodState state = methods.computeIfAbsent(instance, MethodState::new);
            state.callers.add(caller);

            SignFact entry = buildCalleeEntry(call, callee.getIR(), fact);
            if (state.entry.joinFrom(entry)) enqueue(state);
            if (state.returnsNormally) {
                returnsNormally = true;
                returnSign = returnSign.join(state.returnSign);
                returnHeap.joinHeapFrom(state.returnHeap);
            } 
        }
        if (!returnsNormally) {
            fact.markUnreachable();
            return;
        }
        fact.replaceHeapFrom(returnHeap);
        Var result = call.getResult();
        if (result != null && !(result.getType() instanceof ReferenceType)) {
            fact.update(result, returnSign);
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
        entry.joinHeapFrom(callerFact);
        var exp = call.getInvokeExp();
        for (int i = 0; i < exp.getArgCount(); i++) {
            Var argument = exp.getArg(i);
            Var parameter = calleeIR.getParam(i);

            if (parameter.getType() instanceof ReferenceType) continue;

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
        SignValue returnSign = SignValue.BOTTOM;
        boolean returnsNormally = false;
        SignFact returnHeap = new SignFact();
        for (var stmt : state.ir()) {
            SignFact fact = state.in.get(stmt);
            if (fact == null || !fact.isReachable() || !(stmt instanceof Return ret)) continue;

            Var value = ret.getValue();
            if (value == null || value.getType() instanceof ReferenceType) {
                returnsNormally = true;
                returnHeap.markReachable();
                returnHeap.joinHeapFrom(fact);
            } 
            else {
                SignValue sign = StmtSolver.operandSign(ret.getValue(), fact);
                if (sign != SignValue.BOTTOM) {
                    returnsNormally = true;
                    returnSign = returnSign.join(sign);
                    returnHeap.markReachable();
                    returnHeap.joinHeapFrom(fact);
                }
            }
        }
        boolean changed = returnSign != state.returnSign || returnsNormally != state.returnsNormally || !returnHeap.sameHeapAs(state.returnHeap);
        state.returnSign = returnSign;
        state.returnsNormally = returnsNormally;
        state.returnHeap = returnHeap;
        return changed;
    }

    SignFact factBefore(MethodInstance instance, Stmt stmt) {
        MethodState state = methods.get(instance);
        if (state == null) {
            return null;
        }
        return state.in().get(stmt);
    }
}
