package pku;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.New;
import pascal.taie.language.classes.JField;
import pascal.taie.World;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.StoreArray;


public final class PointerSolver {

    // 能保存指向集合的位置。
    private interface Pointer {}
    //局部变量
    private record Local(Context context, Var var) implements Pointer {}
    //静态
    private record StaticField(JField field) implements Pointer {}
    //对象中的字段
    private record InstanceField(New object, JField field) implements Pointer {}
    //数组
    private record ArrayElement(New object) implements Pointer {}
    // 一条尚待处理的新发现：pointer 可以指向 object。
    private record PointEvent(Pointer pointer, New object) {}

    // 每个位置可能指向哪些抽象对象。
    private final Map<Pointer, Set<New>> pointsTo = new HashMap<>();
    // source -> target 表示 pts(source) 包含于 pts(target)。
    private final Map<Pointer, Set<Pointer>> successors = new HashMap<>();
    //待处理
    private final ArrayDeque<PointEvent> worklist = new ArrayDeque<>();
    // 每条分配语句对应的alloc 编号。
    private final Map<New, Integer> allocationIds = new HashMap<>();
    // 查询编号对应的变量。
    private final Map<Integer, Var> queries = new HashMap<>();

    private Set<New> getPointsTo(Pointer pointer) {
        Set<New> result = pointsTo.get(pointer);
        if (result == null) {
            result = new HashSet<>();
            pointsTo.put(pointer, result);
        }
        return result;
    }

    private void addPoint(Pointer pointer, New object) {
        if (getPointsTo(pointer).add(object)) {
            worklist.addLast(new PointEvent(pointer, object));
        }
    }

    private void addEdge(Pointer source, Pointer target) {
        Set<Pointer> targets = successors.computeIfAbsent(source, key -> new HashSet<>());

        if (targets.add(target)) {
            for (New object : getPointsTo(source)) {
                addPoint(target, object);
            }
        }
    }

    private void propagate() {
        while (!worklist.isEmpty()) {
            PointEvent event = worklist.removeFirst();

            Set<Pointer> targets = successors.get(event.pointer());
            if (targets != null) {
                for (Pointer target : targets) {
                    addPoint(target, event.object());
                }
            }

            if (event.pointer() instanceof Local local) {
                Var base = local.var();
                New object = event.object();

                // base.f = value
                for (StoreField store : base.getStoreFields()) {
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = store.getFieldRef().resolve();
                    addEdge(new Local(store.getRValue()), new InstanceField(object, field));
                }

                // result = base.f
                for (LoadField load : base.getLoadFields()) {
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = load.getFieldRef().resolve();
                    addEdge(new InstanceField(object, field), new Local(load.getLValue()));
                }

                // base[index] = value
                for (StoreArray store : base.getStoreArrays()) {
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    addEdge(new Local(store.getRValue()), new ArrayElement(object));
                }

                // result = base[index]
                for (LoadArray load : base.getLoadArrays()) {
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    addEdge(new ArrayElement(object), new Local(load.getLValue()));
                }
            }
        }
    }

    public CourseResult solve() {
        scanMain();
        propagate();
        return collectResults();
    }
        
    private void scanMain() {
        var ir = World.get().getMainMethod().getIR();
        Integer pendingAllocation = null;
        for (var stmt : ir) {
            if (stmt instanceof Invoke call && call.getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) {
                String name = call.getMethodRef().getName();
                var exp = call.getInvokeExp();
                if (name.equals("alloc")) {
                    pendingAllocation =((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                }
                else if (name.equals("test")) {
                    int id =((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                    queries.put(id, exp.getArg(1));
                }
                continue;
            }
            if (stmt instanceof New allocation) {
                if (pendingAllocation != null) {
                    allocationIds.put(allocation, pendingAllocation);
                    pendingAllocation = null;
                }
                addPoint(new Local(allocation.getLValue()),allocation);
            } 
            else if (stmt instanceof Copy copy && copy.getLValue().getType() instanceof ReferenceType) {
                addEdge(new Local(copy.getRValue()), new Local(copy.getLValue()));
            }
            else if (stmt instanceof LoadField load && load.isStatic() && load.getLValue().getType() instanceof ReferenceType) {
                JField field = load.getFieldRef().resolve();
                addEdge(new StaticField(field), new Local(load.getLValue()));
                }
            else if (stmt instanceof StoreField store && store.isStatic() && store.getRValue().getType() instanceof ReferenceType) {
                JField field = store.getFieldRef().resolve();
                addEdge(new Local(store.getRValue()), new StaticField(field));
            }
        }
    }

    private CourseResult collectResults() {
        CourseResult result = new CourseResult();
        for (var query : queries.entrySet()) {
            int queryId = query.getKey();
            Var variable = query.getValue();

            Set<Integer> ids = new HashSet<>();

            for (New object : getPointsTo(new Local(variable))) {
                Integer allocationId = allocationIds.get(object);

                if (allocationId != null) {
                    ids.add(allocationId);
                }
            }

            result.pointsTo(queryId, ids);
        }
        return result;
    }
}