package pku;

import pascal.taie.analysis.graph.cfg.CFGEdge;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;

final class StmtSolver {
    private StmtSolver() { }

    static void transfer(Stmt stmt, SignFact fact) {
        if (!fact.isReachable()) return;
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

    static SignFact transferEdge(CFGEdge<Stmt> edge, SignFact source) {
        SignFact fact = source.copy();

        if (!fact.isReachable() || !(edge.source() instanceof If branch)) {
            return fact;
        }

        var condition = branch.getCondition();
        Var left = condition.getOperand1();
        Var right = condition.getOperand2();
        var operator = condition.getOperator();
        if (edge.getKind() == CFGEdge.Kind.IF_FALSE) {
            operator = negateCondition(operator);
        }

        SignValue leftSign = operandSign(left, fact);
        SignValue rightSign = operandSign(right, fact);
        if (leftSign == SignValue.BOTTOM || rightSign == SignValue.BOTTOM) {
            fact.markUnreachable();
            return fact;
        }
        if (left == right) {
            if (!compare(operator, 0, 0)) fact.markUnreachable();
            return fact;
        }
        if (left.isConst() && left.getConstValue() instanceof IntLiteral leftLiteral
                && right.isConst() && right.getConstValue() instanceof IntLiteral rightLiteral) {
            if (!compare(operator, leftLiteral.getValue(), rightLiteral.getValue())) {
                fact.markUnreachable();
            }
            return fact;
        }

        SignValue allowedLeft = SignValue.BOTTOM;
        SignValue allowedRight = SignValue.BOTTOM;
        var atoms = new SignValue[] {SignValue.NEGATIVE, SignValue.ZERO, SignValue.POSITIVE};

        for (SignValue leftAtom : atoms) {
            if (leftSign.meet(leftAtom) == SignValue.BOTTOM) continue;
            for (SignValue rightAtom : atoms) {
                if (rightSign.meet(rightAtom) == SignValue.BOTTOM) continue;
                if (canSatisfy(operator, leftAtom, rightAtom)) {
                    allowedLeft = allowedLeft.join(leftAtom);
                    allowedRight = allowedRight.join(rightAtom);
                }
            }
        }
        if (allowedLeft == SignValue.BOTTOM) {
            fact.markUnreachable();
        }
        else {
            fact.update(left, leftSign);
            fact.update(right, rightSign);
            fact.refine(left, allowedLeft);
            fact.refine(right, allowedRight);
        }
        return fact;
    }

    static SignValue operandSign(Var variable, SignFact fact) {
        if (variable.isConst() && variable.getConstValue() instanceof IntLiteral literal) {
            return SignValue.from_int(literal.getValue());
        }
        return fact.get(variable);
    }

    private static ConditionExp.Op negateCondition(ConditionExp.Op operator) {
        return switch (operator) {
            case EQ -> ConditionExp.Op.NE;
            case NE -> ConditionExp.Op.EQ;
            case LT -> ConditionExp.Op.GE;
            case LE -> ConditionExp.Op.GT;
            case GT -> ConditionExp.Op.LE;
            case GE -> ConditionExp.Op.LT;
        };
    }

    private static int transferforcompare(SignValue v){
        if (v == SignValue.POSITIVE) return 1;
        if (v == SignValue.NEGATIVE) return -1;
        else return 0;
    }
    private static boolean canSatisfy(ConditionExp.Op operator, SignValue left, SignValue right) {
        if (left == right && left != SignValue.ZERO) return true;
        return compare(operator, transferforcompare(left), transferforcompare(right));
    }

    private static boolean compare(ConditionExp.Op operator, int left, int right) {
        return switch (operator) {
            case EQ -> left == right;
            case NE -> left != right;
            case LT -> left < right;
            case LE -> left <= right;
            case GT -> left > right;
            case GE -> left >= right;
        };
    }

}
