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
import pascal.taie.language.classes.JMethod;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.exp.NewMultiArray;
import pascal.taie.ir.stmt.Cast;

public final class PointerSolver {

    // 能保存指向集合的位置。
    private interface Pointer {}
    //空上下文
    private static final AnalysisContext EMPTY_CONTEXT = AnalysisContext.EMPTY;
    //局部变量
    private record Local(AnalysisContext context, Var var) implements Pointer {}
    //静态
    private record StaticField(JField field) implements Pointer {}

    record HeapObject(New site, int level) {}

    //对象中的字段
    private record InstanceField(HeapObject object, JField field) implements Pointer {}

    //数组
    private enum ArrayPart {
        ZERO,
        POSITIVE
    }
    //pointer 可以指向 object。
    private record ArrayElement(HeapObject object, ArrayPart part) implements Pointer {}   

    private record PointEvent(Pointer pointer, HeapObject object) {}

    // 每个位置可能指向哪些抽象对象。
    private final Map<Pointer, Set<HeapObject>> pointsTo = new HashMap<>();
    // source -> target 表示 pts(source) 包含于 pts(target)。
    private final Map<Pointer, Set<Pointer>> successors = new HashMap<>();
    //待处理
    private final ArrayDeque<PointEvent> worklist = new ArrayDeque<>();
    // 每条分配语句对应的alloc 编号。
    private final Map<New, Integer> allocationIds = new HashMap<>();
    // 查询编号对应的变量。
    private final Map<Integer, Set<Local>> queries = new HashMap<>();
    
    private final ArrayDeque<MethodInstance> methodWorklist = new ArrayDeque<>();

    private final Set<MethodInstance> discoveredMethods = new HashSet<>();

    private final CallTargetResolver callTargetResolver = new CallTargetResolver();

    private final TrivialSolver signSolver;

    public PointerSolver() {
        this(null);
    }

    PointerSolver(TrivialSolver signSolver) {
        this.signSolver = signSolver;
    }

    private boolean isReachable(MethodInstance instance, Stmt stmt) {
        return signSolver == null || signSolver.isReachable(instance, stmt);
    }

    boolean sameResultAs(PointerSolver other) {
        return pointsTo.equals(other.pointsTo) && successors.equals(other.successors) && discoveredMethods.equals(other.discoveredMethods) && queries.equals(other.queries);
    }

    private void enqueueMethod(JMethod method, AnalysisContext context) {
        MethodInstance instance = new MethodInstance(method, context);
        if (discoveredMethods.add(instance)) {
            methodWorklist.addLast(instance);
        }
    }

    private Set<HeapObject> getPointsTo(Pointer pointer) {
        Set<HeapObject> result = pointsTo.get(pointer);
        if (result == null) {
            result = new HashSet<>();
            pointsTo.put(pointer, result);
        }
        return result;
    }

    Set<HeapObject> pointsTo(AnalysisContext context, Var variable) {
        return Set.copyOf(pointsTo.getOrDefault(new Local(context, variable), Set.of()));
    }

    private void addPoint(Pointer pointer, HeapObject object) {
        if (getPointsTo(pointer).add(object)) {
            worklist.addLast(new PointEvent(pointer, object));
        }
    }

    private void addEdge(Pointer source, Pointer target) {
        Set<Pointer> targets = successors.computeIfAbsent(source, key -> new HashSet<>());

        if (targets.add(target)) {
            for (HeapObject object : getPointsTo(source)) {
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
                HeapObject object = event.object();
                AnalysisContext context = local.context();
                MethodInstance instance = new MethodInstance(base.getMethod(), context);
                // base.f = value
                for (StoreField store : base.getStoreFields()) {
                    if (!isReachable(instance, store)) continue;
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = store.getFieldRef().resolve();
                    addEdge(new Local(context, store.getRValue()), new InstanceField(object, field));
                }

                // result = base.f
                for (LoadField load : base.getLoadFields()) {
                    if (!isReachable(instance, load)) continue;
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = load.getFieldRef().resolve();
                    addEdge(new InstanceField(object, field), new Local(context, load.getLValue()));
                }

                // base[index] = value
                for (StoreArray store : base.getStoreArrays()) {
                    if (!isReachable(instance, store)) continue;
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    Var index = store.getArrayAccess().getIndex();

                    for (ArrayPart part : arrayParts(instance, store, index)) {
                        addEdge(new Local(context, store.getRValue()), new ArrayElement(object, part));
                    }               
                }

                // result = base[index]
                for (LoadArray load : base.getLoadArrays()) {
                    if (!isReachable(instance, load)) continue;
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    Var index = load.getArrayAccess().getIndex();

                    for (ArrayPart part : arrayParts(instance, load, index)) {
                        addEdge(new ArrayElement(object, part), new Local(context, load.getLValue()));
                    }    
                }
            }
        }
    }

    private void processCall(Invoke call, AnalysisContext callerContext, JMethod target) {
        AnalysisContext calleeContext = callerContext.push(call);
        enqueueMethod(target, calleeContext);
        var calleeIR = target.getIR();
        var exp = call.getInvokeExp();

        //接收对象 -> 被调用者的this
        if (exp instanceof InvokeInstanceExp instanceExp) {
            addEdge(new Local(callerContext, instanceExp.getBase()), new Local(calleeContext, calleeIR.getThis()));
        }

        // 实参 -> 形参
        for (int i = 0; i < exp.getArgCount(); i++) {
            Var argument = exp.getArg(i);
            Var parameter = calleeIR.getParam(i);
            if (parameter.getType() instanceof ReferenceType) {
                addEdge(new Local(callerContext, argument), new Local(calleeContext, parameter));
            }
        }

        // 被调用者的返回变量 -> 调用结果
        Var result = call.getResult();
        if (result != null && result.getType() instanceof ReferenceType) {
            MethodInstance calleeInstance = new MethodInstance(target, calleeContext);
            for (Stmt stmt : calleeIR) {
                if (!(stmt instanceof Return ret) || ret.getValue() == null || !isReachable(calleeInstance, stmt)) {
                    continue;
                }

                addEdge(new Local(calleeContext, ret.getValue()), new Local(callerContext, result));
            }
        }
    }

    public CourseResult solve() {
        enqueueMethod(World.get().getMainMethod(), EMPTY_CONTEXT);
        while (! methodWorklist.isEmpty()) {
            MethodInstance instance = methodWorklist.removeFirst();
            scanMethod(instance);
        }
        propagate();
        return collectResults();
    }
        
    private void scanMethod(MethodInstance instance) {
        AnalysisContext context = instance.context();
        var ir = instance.method().getIR();
        Integer pendingAllocation = null;
        for (var stmt : ir) {
            if (stmt instanceof Invoke call && CallSolver.isBenchmarkCall(call) && call.getMethodRef().getName().equals("alloc")) {
                pendingAllocation =((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
                continue;
            }
            if (stmt instanceof New allocation && pendingAllocation != null) {
                allocationIds.put(allocation, pendingAllocation);
                pendingAllocation = null;
            }
            // 不可达语句不产生指向约束。
            if (!isReachable(instance, stmt)) {
                continue;
            }

            if (stmt instanceof Invoke call && CallSolver.isBenchmarkCall(call)) {
                if (call.getMethodRef().getName().equals("test")) {
                    var exp = call.getInvokeExp();
                    int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                    queries.computeIfAbsent(id, key -> new HashSet<>()).add(new Local(context, exp.getArg(1)));
                }
                continue;
            }
            if (stmt instanceof Invoke call) {
                for (JMethod target : callTargetResolver.resolve(call)) {
                    processCall(call, context, target);
                }
                continue;
            }
            if (stmt instanceof New allocation) {
                HeapObject object = new HeapObject(allocation, 0);
                addPoint(new Local(context, allocation.getLValue()),object);
                if (allocation.getRValue() instanceof NewMultiArray multiArray) {
                    processNewMultiArray(allocation, multiArray);
                }
            } 
            else if (stmt instanceof Copy copy && copy.getLValue().getType() instanceof ReferenceType) {
                addEdge(new Local(context, copy.getRValue()), new Local(context, copy.getLValue()));
            }
            else if (stmt instanceof Cast cast && cast.getLValue().getType() instanceof ReferenceType) {
                Var source = cast.getRValue().getValue();
                addEdge(new Local(context, source), new Local(context, cast.getLValue()));
            }
            else if (stmt instanceof LoadField load && load.isStatic() && load.getLValue().getType() instanceof ReferenceType) {
                JField field = load.getFieldRef().resolve();
                addEdge(new StaticField(field), new Local(context, load.getLValue()));
                }
            else if (stmt instanceof StoreField store && store.isStatic() && store.getRValue().getType() instanceof ReferenceType) {
                JField field = store.getFieldRef().resolve();
                addEdge(new Local(context, store.getRValue()), new StaticField(field));
            }
        }
    }

    private CourseResult collectResults() {
        CourseResult result = new CourseResult();
        for (var query : queries.entrySet()) {
            int queryId = query.getKey();
            Set<Integer> ids = new HashSet<>();

            for (Local v : query.getValue()){
                for (HeapObject object : getPointsTo(v)) {
                    if (object.level() != 0) continue;
    
                    Integer allocationId = allocationIds.get(object.site());
                    if (allocationId != null) {
                        ids.add(allocationId);
                    }
                }
            }

            result.pointsTo(queryId, ids);
        }
        return result;
    }

    private Set<ArrayPart> arrayParts(MethodInstance instance, Stmt stmt, Var index) {
        SignValue sign;
        if (index.isConst() && index.getConstValue() instanceof IntLiteral literal) {
            sign = SignValue.from_int(literal.getValue());
        } else if (signSolver == null) {
            sign = SignValue.ANYTHING;
        } else {
            sign = signSolver.signBefore(instance, stmt, index);
        }

        // 暂时没有下标信息时，保守地考虑两个分区。
        // 语句是否不可达，由外面的可达性检查负责。
        if (sign == SignValue.BOTTOM) {
            sign = SignValue.ANYTHING;
        }

        Set<ArrayPart> parts = new HashSet<>();
        if (sign.meet(SignValue.ZERO) != SignValue.BOTTOM) {
            parts.add(ArrayPart.ZERO);
        }
        if (sign.meet(SignValue.POSITIVE) != SignValue.BOTTOM) {
            parts.add(ArrayPart.POSITIVE);
        }
        return parts;
    }

    private void processNewMultiArray( New site, NewMultiArray allocation) {
        for (int level = 0; level + 1 < allocation.getLengthCount(); level++) {
            HeapObject parent = new HeapObject(site, level);
            HeapObject child = new HeapObject(site, level + 1);

            Var length = allocation.getLength(level);

            if (length.isConst() && length.getConstValue() instanceof IntLiteral literal) {
                int size = literal.getValue();
                if (size <= 0) {
                    break;
                }
                addPoint(new ArrayElement(parent, ArrayPart.ZERO), child);

                if (size > 1) {
                    addPoint(new ArrayElement(parent, ArrayPart.POSITIVE), child);
                }
            } 
            else {
                // 长度未知时，保守考虑两个分区。
                addPoint(new ArrayElement(parent, ArrayPart.ZERO), child);
                addPoint(new ArrayElement(parent, ArrayPart.POSITIVE), child);
            }
        }
    }
}