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


public final class PointerSolver {

    // 能保存指向集合的位置。
    private interface Pointer {}
    //上下文
    private record Context(Invoke older, Invoke recent) {
        Context push(Invoke call) {
            return new Context(recent, call);
        }
    }
    //空上下文
    private static final Context EMPTY_CONTEXT = new Context(null, null);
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
    //方法实例
    private record MethodInstance(JMethod method, Context context) {}

    // 每个位置可能指向哪些抽象对象。
    private final Map<Pointer, Set<New>> pointsTo = new HashMap<>();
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

    private void enqueueMethod(JMethod method, Context context) {
        MethodInstance instance = new MethodInstance(method, context);
        if (discoveredMethods.add(instance)) {
            methodWorklist.addLast(instance);
        }
    }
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
                Context context = local.context();

                // base.f = value
                for (StoreField store : base.getStoreFields()) {
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = store.getFieldRef().resolve();
                    addEdge(new Local(context, store.getRValue()), new InstanceField(object, field));
                }

                // result = base.f
                for (LoadField load : base.getLoadFields()) {
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    JField field = load.getFieldRef().resolve();
                    addEdge(new InstanceField(object, field), new Local(context, load.getLValue()));
                }

                // base[index] = value
                for (StoreArray store : base.getStoreArrays()) {
                    if (!(store.getRValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    addEdge(new Local(context, store.getRValue()), new ArrayElement(object));
                }

                // result = base[index]
                for (LoadArray load : base.getLoadArrays()) {
                    if (!(load.getLValue().getType() instanceof ReferenceType)) {
                        continue;
                    }
                    addEdge(new ArrayElement(object), new Local(context, load.getLValue()));
                }
            }
        }
    }

    private void processCall(Invoke call, Context callerContext, JMethod target) {
        Context calleeContext = callerContext.push(call);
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
            for (Var returned : calleeIR.getReturnVars()) {
                addEdge(new Local(calleeContext, returned), new Local(callerContext, result));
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
        Context context = instance.context();
        var ir = instance.method().getIR();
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
                    queries.computeIfAbsent(id, key -> new HashSet<>()).add(new Local(context, exp.getArg(1)));
                }
                continue;
            }
            if(stmt instanceof Invoke call) {
                for (JMethod target : callTargetResolver.resolve(call)) {
                    processCall(call, context, target);
                }
                continue;
            }
            if (stmt instanceof New allocation) {
                if (pendingAllocation != null) {
                    allocationIds.put(allocation, pendingAllocation);
                    pendingAllocation = null;
                }
                addPoint(new Local(context, allocation.getLValue()),allocation);
            } 
            else if (stmt instanceof Copy copy && copy.getLValue().getType() instanceof ReferenceType) {
                addEdge(new Local(context, copy.getRValue()), new Local(context, copy.getLValue()));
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
                for (New object : getPointsTo(v)) {
                    Integer allocationId = allocationIds.get(object);
                    if (allocationId != null) {
                        ids.add(allocationId);
                    }
                }
            }

            result.pointsTo(queryId, ids);
        }
        return result;
    }
}