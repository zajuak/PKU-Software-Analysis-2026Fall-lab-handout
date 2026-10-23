package pku;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import pascal.taie.World;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;

/** A1 forward sign analysis using a CFG worklist. */
public final class TrivialSolver {
    public CourseResult solve() {
        var ir = World.get().getMainMethod().getIR();
        var config = AnalysisConfig.of(CFGBuilder.ID, "exception", null, "dump", false);
        var cfg = new CFGBuilder(config).analyze(ir);

        // Each node owns independent input and output states.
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
            for (var pred : cfg.getPredsOf(stmt)) {
                newIn.joinFrom(out.get(pred));
            }
            in.put(stmt, newIn);

            SignFact newOut = newIn.copy();
            transfer(stmt, newOut);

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

        // Read query inputs only after the worklist reaches a fixed point.
        var result = new CourseResult();
        for (var stmt : ir) {
            if (stmt instanceof Invoke call) {
                var exp = call.getInvokeExp();
                var ref = exp.getMethodRef();
                if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark") && ref.getName().equals("testSign")) {
                    int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                    Var variable = exp.getArg(1);
                    SignValue sign = in.get(stmt).get(variable);
                    result.sign(id, formatSign(sign));
                }
            }
        }
        return result;
    }

    private void transfer(Stmt stmt, SignFact fact) {
        if (!(stmt instanceof DefinitionStmt<?, ?> assign) || !(assign.getLValue() instanceof Var variable)) {
            return;
        }

        var rhs = assign.getRValue();
        SignValue sign;
        if (rhs instanceof IntLiteral literal) {
            sign = SignValue.from_int(literal.getValue());
        }
        else if (rhs instanceof Var source) {
            sign = fact.get(source);
        }
        else if (rhs instanceof ArithmeticExp exp) {
            SignValue left = fact.get(exp.getOperand1());
            SignValue right = fact.get(exp.getOperand2());
            sign = switch (exp.getOperator()) {
                case ADD -> left.add(right);
                case SUB -> left.minus(right);
                case MUL -> left.multiply(right);
                case DIV -> left.div(right);
                case REM -> left.mod(right);
            };
        } else if (rhs instanceof NegExp exp) {
            sign = fact.get(exp.getOperand()).negate();
        } else if (rhs instanceof ArrayLengthExp) {
            sign = SignValue.NONE_NEGATIVE;
        } else {
            sign = SignValue.ANYTHING;
        }
        fact.update(variable, sign);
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

class SignFact {
    private final Map<Var, SignValue> values = new HashMap<>();

    public SignValue get(Var variable) {
        return values.getOrDefault(variable, SignValue.BOTTOM);
    }

    public boolean update(Var variable, SignValue sign) {
        Objects.requireNonNull(variable);
        Objects.requireNonNull(sign);
        SignValue old = get(variable);
        if (old == sign) return false;
        if (sign == SignValue.BOTTOM) {
            values.remove(variable);
        } else {
            values.put(variable, sign);
        }
        return true;
    }

    public SignFact copy() {
        SignFact result = new SignFact();
        result.values.putAll(values);
        return result;
    }

    public boolean copyFrom(SignFact other) {
        if (equals(other)) return false;
        values.clear();
        values.putAll(other.values);
        return true;
    }
    public boolean joinFrom(SignFact other) {
        boolean changed = false;
        for (var entry : other.values.entrySet()) {
            Var variable = entry.getKey();
            SignValue merged = get(variable).join(entry.getValue());
            changed |= update(variable, merged);
        }
        return changed;
    }

    @Override
    public boolean equals(Object obj) {
        return obj instanceof SignFact other && values.equals(other.values);
    }

    @Override
    public int hashCode() {
        return values.hashCode();
    }

    @Override
    public String toString() {
        return values.toString();
    }
}
