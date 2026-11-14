package pku;

import java.util.Set;
import java.util.HashSet;

import pascal.taie.World;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;


final class CallTargetResolver {

    Set<JMethod> resolve(Invoke call){
        if (call.isStatic() || call.isSpecial()) {
            return Set.of(call.getMethodRef().resolve());
        }
        if (call.isVirtual() || call.isInterface()) {
            return resolveCHA(call);
        }
        return Set.of();        
    }
    
    private boolean isSubtype(JClass candidate, JClass declaredType) {
        if (candidate == null)  return false;
        if (candidate.equals(declaredType)) return true;
        if (isSubtype(candidate.getSuperClass(), declaredType)) return true;
        for (JClass interfaceType : candidate.getInterfaces()) {
            if (isSubtype(interfaceType, declaredType)) {
                return true;
            }
        }
        return false;
    }

    private JMethod lookupImplementation(JClass candidate, Subsignature signature) {
        for (JClass current = candidate; current != null; current = current.getSuperClass()) {
            JMethod method = current.getDeclaredMethod(signature);
            if (method != null) {
                if (method.isAbstract() || method.isStatic()) {
                    return null;
                }
                return method;
            }
        }

        return null;
    }

    private Set<JMethod> resolveCHA(Invoke call) {
        Set<JMethod> targets = new HashSet<>();
        InvokeInstanceExp exp = (InvokeInstanceExp) call.getInvokeExp();

        if (!(exp.getBase().getType() instanceof ClassType receiverType)) {
            return targets;
        }

        JClass declaredType = receiverType.getJClass();
        Subsignature signature = call.getMethodRef().getSubsignature();
        var hierarchy = World.get().getClassHierarchy();

        for (JClass candidate : hierarchy.applicationClasses().toList()) {
            if (candidate.isInterface() || candidate.isAbstract()) {
                continue;
            }
            if (!isSubtype(candidate, declaredType)) {
                continue;
            }
            JMethod target = lookupImplementation(candidate, signature);
            if (target != null) {
                targets.add(target);
            }
        }

        return targets;
    }
}
