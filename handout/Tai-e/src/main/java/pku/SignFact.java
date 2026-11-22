package pku;

import java.util.HashMap;
import java.util.Map;
import java.util.Objects;

import pascal.taie.language.classes.JField;
import pascal.taie.ir.exp.Var;
import pku.PointerSolver.HeapObject;

class SignFact {
    private final Map<Var, SignValue> values = new HashMap<>();

    // 某个抽象对象的某个整数域。
    private record IntField(HeapObject object, JField field) {}

    private final Map<IntField, SignValue> heap = new HashMap<>();

    // 分配次数上界表，0：尚未分配；1：至多一个；2：可能多个。
    private final Map<HeapObject, Integer> allocationCounts = new HashMap<>();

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
        heap.clear();
        allocationCounts.clear();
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
        result.heap.putAll(heap);
        result.reachable = reachable;
        result.allocationCounts.putAll(allocationCounts);
        return result;
    }

    public boolean copyFrom(SignFact other) {
        if (equals(other)) return false;
        values.clear();
        values.putAll(other.values);
        heap.clear();
        heap.putAll(other.heap);
        reachable = other.reachable;
        allocationCounts.clear();
        allocationCounts.putAll(other.allocationCounts);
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
        //合并局部变量
        for (var entry : other.values.entrySet()) {
            Var variable = entry.getKey();
            SignValue merged = get(variable).join(entry.getValue());
            changed |= update(variable, merged);
        }
        //合并整数域
        for (var entry : other.heap.entrySet()) {
            IntField location = entry.getKey();
            changed |= joinField(location.object(), location.field(), entry.getValue());
        }
        changed |= joinAllocationCountsFrom(other);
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
        return obj instanceof SignFact other && values.equals(other.values) && heap.equals(other.heap) && allocationCounts.equals(other.allocationCounts) && other.reachable == isReachable();
    }

    @Override
    public int hashCode() {
        return Objects.hash(reachable, values, heap, allocationCounts);
    }

    @Override
    public String toString() {
        return values.toString();
    }

    //处理域
    //读取字段符号
    SignValue getField(HeapObject object, JField field) {
        return heap.getOrDefault(new IntField(object, field), SignValue.BOTTOM);
    }

    //替换符号
    boolean updateField(HeapObject object, JField field, SignValue sign) {
        Objects.requireNonNull(sign);
        IntField location = new IntField(object, field);
        SignValue old = getField(object, field);

        if (old == sign) {
            return false;
        }
        if (sign == SignValue.BOTTOM) {
            heap.remove(location);
        } else {
            heap.put(location, sign);
        }
        return true;
    }

    //合并字段
    boolean joinField(HeapObject object, JField field, SignValue sign) {
        return updateField(object, field, getField(object, field).join(sign));
    }

    //合并堆
    boolean joinHeapFrom(SignFact other) {
        if (!other.isReachable()) {
            return false;
        }
        boolean changed = false;
        for (var entry : other.heap.entrySet()) {
            IntField location = entry.getKey();
            changed |= joinField(location.object(), location.field(), entry.getValue());
        }
        changed |= joinAllocationCountsFrom(other);
        return changed;
    }
    //替换
    void replaceHeapFrom(SignFact other) {
        if (this == other) return;
        heap.clear();
        heap.putAll(other.heap);
        allocationCounts.clear();
        allocationCounts.putAll(other.allocationCounts);    
    }
    boolean sameHeapAs(SignFact other) {
        return heap.equals(other.heap) && allocationCounts.equals(other.allocationCounts);
    }

    void recordAllocation(HeapObject object) {
        int old = allocationCounts.getOrDefault(object, 0);
        allocationCounts.put(object, Math.min(2, old + 1));
    }

    boolean isSingletonObject(HeapObject object) {
        return allocationCounts.getOrDefault(object, 0) == 1;
    }

    private boolean joinAllocationCountsFrom(SignFact other) {
        boolean changed = false;

        for (var entry : other.allocationCounts.entrySet()) {
            HeapObject object = entry.getKey();
            int old = allocationCounts.getOrDefault(object, 0);
            int merged = Math.max(old, entry.getValue());
            if (merged != old) {
                allocationCounts.put(object, merged);
                changed = true;
            }
        }
        return changed;
    }
}
