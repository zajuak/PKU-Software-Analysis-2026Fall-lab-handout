package pku;

public enum SignValue {
    BOTTOM,
    POSITIVE,
    NEGATIVE,
    ZERO,
    NONE_NEGATIVE,
    NONE_POSITIVE,
    ANYTHING;

    public static SignValue from_int (int v){
        if (v > 0) return  POSITIVE;
        else if (v < 0) return NEGATIVE;
        else return ZERO;
    }

    private boolean isNonNegative() {
        return this == POSITIVE || this == ZERO || this == NONE_NEGATIVE;
    }

    private boolean isNonPositive() {
        return this == NEGATIVE || this == ZERO || this == NONE_POSITIVE;
    }
    
    //合并
    public SignValue join(SignValue other) {
        if (this == BOTTOM) return other;
        if (other == BOTTOM) return this;
        if (this == other) return this;
        if (this.isNonNegative() && other.isNonNegative()) return NONE_NEGATIVE;
        if (this.isNonPositive() && other.isNonPositive()) return NONE_POSITIVE;
        return ANYTHING;
    }

    //分支
    public SignValue meet(SignValue other){
        if (this == other) return this;
        if (this == ANYTHING) return  other;
        if (other == ANYTHING ) return  this;
        if (this == BOTTOM || other == BOTTOM) return BOTTOM;
        if ((this == POSITIVE && other == NONE_NEGATIVE) || (this == NONE_NEGATIVE && other == POSITIVE)) return  POSITIVE;
        if ((this == NEGATIVE && other == NONE_POSITIVE) || (this == NONE_POSITIVE && other == NEGATIVE)) return  NEGATIVE;
        if ((this == NONE_NEGATIVE && other == NONE_POSITIVE) || (this == NONE_POSITIVE && other == NONE_NEGATIVE)) return  ZERO;
        if ((this == ZERO && (other == NONE_NEGATIVE || other == NONE_POSITIVE))
            ||(other == ZERO &&(this == NONE_NEGATIVE || this == NONE_POSITIVE))) return ZERO;
        return  BOTTOM;
    }

    public SignValue negate() {
        if (this == POSITIVE) return NEGATIVE;
        if (this == NEGATIVE) return POSITIVE;
        if (this == NONE_NEGATIVE) return NONE_POSITIVE;
        if (this == NONE_POSITIVE) return NONE_NEGATIVE;
        return this;
    }
    public SignValue add(SignValue other) {
        if (this == BOTTOM || other == BOTTOM) return BOTTOM;
        if (this == other) return this;
        if (this == ZERO) return  other;
        if (other == ZERO) return this;
        if (this.isNonNegative() && other.isNonNegative()) {
            if (this == POSITIVE || other == POSITIVE) return POSITIVE;
            return NONE_NEGATIVE;
        }
        if (this.isNonPositive() && other.isNonPositive()) {
            if (this == NEGATIVE || other == NEGATIVE) return NEGATIVE;
            return NONE_POSITIVE;
        }
        return ANYTHING;
    }
    public SignValue minus(SignValue other){
        return add(other.negate());
    }
    public SignValue multiply(SignValue other) {
        if (this == BOTTOM || other == BOTTOM) return BOTTOM;
        if (this == ZERO || other == ZERO) return ZERO;
        boolean bothNonZero = (this == POSITIVE || this == NEGATIVE) && (other == POSITIVE || other == NEGATIVE);
        if ((this.isNonNegative() && other.isNonNegative()) || (this.isNonPositive() && other.isNonPositive())) {
            return bothNonZero ? POSITIVE : NONE_NEGATIVE;
        }
        if ((this.isNonNegative() && other.isNonPositive()) || (this.isNonPositive() && other.isNonNegative())) {
            return bothNonZero ? NEGATIVE : NONE_POSITIVE;
        }
        return ANYTHING;
    }
    public SignValue div(SignValue other) {
        if (this == BOTTOM || other == BOTTOM) return BOTTOM;
        // A definite zero divisor has no normal arithmetic result.
        if (other == ZERO) return BOTTOM;
        if (this == ZERO) return ZERO;
        // Integer division can truncate a nonzero quotient to zero.
        if ((this.isNonNegative() && other.isNonNegative()) || (this.isNonPositive() && other.isNonPositive())) {
            return NONE_NEGATIVE;
        }
        if ((this.isNonNegative() && other.isNonPositive()) || (this.isNonPositive() && other.isNonNegative())) {
            return NONE_POSITIVE;
        }
        return ANYTHING;
    }

    public SignValue mod(SignValue other) {
        if (this == BOTTOM || other == BOTTOM) return BOTTOM;
        if (other == ZERO) return BOTTOM;
        if (this == ZERO) return ZERO;

        if (this.isNonNegative()) return NONE_NEGATIVE;
        if (this.isNonPositive()) return NONE_POSITIVE;
        return ANYTHING;
    }
}
