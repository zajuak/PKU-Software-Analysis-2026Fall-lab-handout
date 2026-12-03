package pku;

import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.BooleanFormulaManager;
import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.SolverContext;

import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;

import java.util.Map;

/** Translates IR expressions into SMT formulas using the current environment. */
final class SymbolicEvaluator {
    private final IntegerFormulaManager integers;
    private final BooleanFormulaManager booleans;

    SymbolicEvaluator(SolverContext context) {
        var formulas = context.getFormulaManager();
        integers = formulas.getIntegerFormulaManager();
        booleans = formulas.getBooleanFormulaManager();
    }

    IntegerFormula eval(RValue value, Map<Var, IntegerFormula> env) {
        if (value instanceof IntLiteral literal) {
            return integers.makeNumber(literal.getValue());
        }

        if (value instanceof Var variable) {
            // Tai-e 可能用一个带常量值的 Var 表示整数常量。
            if (variable.isConst() && variable.getConstValue() instanceof IntLiteral literal) {
                return integers.makeNumber(literal.getValue());
            }
            IntegerFormula result = env.get(variable);
            if (result == null) {
                throw new IllegalStateException("Missing symbolic value: " + variable);
            }
            return result;
        }

        if (value instanceof NegExp expression) {
            return integers.negate(eval(expression.getOperand(), env));
        }

        if (value instanceof ArithmeticExp expression) {
            IntegerFormula left = eval(expression.getOperand1(), env);
            IntegerFormula right = eval(expression.getOperand2(), env);

            return switch (expression.getOperator()) {
                case ADD -> integers.add(left, right);
                case SUB -> integers.subtract(left, right);
                case MUL -> integers.multiply(left, right);
                case DIV, REM -> throw new UnsupportedOperationException("B1 does not require division or remainder");
            };
        }

        throw new UnsupportedOperationException("Unsupported expression: " + value);
    }

    BooleanFormula evalCondition(ConditionExp condition, Map<Var, IntegerFormula> env) {
        IntegerFormula left = eval(condition.getOperand1(), env);
        IntegerFormula right = eval(condition.getOperand2(), env);

        return switch (condition.getOperator()) {
            case EQ -> integers.equal(left, right);
            case NE -> booleans.not(integers.equal(left, right));
            case LT -> integers.lessThan(left, right);
            case LE -> integers.lessOrEquals(left, right);
            case GT -> integers.greaterThan(left, right);
            case GE -> integers.greaterOrEquals(left, right);
        };
    }
}
