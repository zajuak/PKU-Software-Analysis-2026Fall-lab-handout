package pku;

import java.util.HashMap;
import java.util.Map;
import java.util.Objects;

import pascal.taie.ir.exp.Var;

class SignFact {
    private final Map<Var, SignValue> values = new HashMap<>();

    private boolean reachable = false;

    public boolean isReachable() {
        return reachable;
    }

    public void markReachable() {
        reachable = true;
    }

    public void markUnreachable() {
        reachable = false;
        values.clear();
    }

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
        if(isReachable()) result.markReachable();
        else result.markUnreachable();
        return result;
    }

    public boolean copyFrom(SignFact other) {
        if (equals(other)) return false;
        values.clear();
        values.putAll(other.values);
        if(other.isReachable()) markReachable();
        else markUnreachable();
        return true;
    }
    public boolean joinFrom(SignFact other) {
        if (!other.isReachable()) {
            return false;
        }
        if (!isReachable()) {
            return copyFrom(other);
        }
        boolean changed = false;
        for (var entry : other.values.entrySet()) {
            Var variable = entry.getKey();
            SignValue merged = get(variable).join(entry.getValue());
            changed |= update(variable, merged);
        }
        return changed;
    }
    
    public void refine(Var variable, SignValue allowed) {
        if (!isReachable()) {
            return;
        }

        SignValue narrowed = get(variable).meet(allowed);

        if (narrowed == SignValue.BOTTOM) markUnreachable();
        else update(variable, narrowed);
    }

    @Override
    public boolean equals(Object obj) {
        return obj instanceof SignFact other && values.equals(other.values) && other.isReachable() == isReachable();
    }

    @Override
    public int hashCode() {
        return Objects.hash(reachable, values);
    }

    @Override
    public String toString() {
        return values.toString();
    }
}
