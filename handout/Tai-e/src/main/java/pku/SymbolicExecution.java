package pku;

import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.stmt.Invoke;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.SolverException;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.*;
import java.util.TreeSet;

/** Runnable entry for the student's whole symbolic-execution project. */
public class SymbolicExecution extends ProgramAnalysis<Void> {
    public static final String ID = "pku-se";
    public SymbolicExecution(AnalysisConfig config) { super(config); }
    @Override public Void analyze() {
        var ids = new TreeSet<Integer>();
        World.get().getClassHierarchy().applicationClasses().forEach(c -> {
            if (!c.getName().startsWith("benchmark.")) c.getDeclaredMethods().forEach(m -> {
                if (!m.isAbstract() && !m.isNative()) for (var stmt : m.getIR()) {
                    if (stmt instanceof Invoke invoke) {
                        var exp = invoke.getInvokeExp();
                        if (exp.getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                                && exp.getMethodRef().getName().equals("reach"))
                            ids.add(((IntLiteral) exp.getArg(0).getConstValue()).getValue());
                    }
                }
            });
        });
        // Replace this baseline with your own state exploration and SMT solving.
        // Merely visiting reach is insufficient: continue to normal entry return.
        var world = World.get();
        var className = world.getOptions().getInputClasses().get(0);
        var entryClass = world.getClassHierarchy().getClass(className);
        var entry = entryClass.getDeclaredMethod(entryClass.getSimpleName());

        try (var context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
            var witnesses = Executor.execute(entry.getIR(), context);
            var lines = ids.stream().map(id -> id + ": " + witnesses.getOrDefault(id, "unreachable")).toList();
            Files.write(world.getOptions().getOutputFile().toPath(), lines);
        } 
        catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IllegalStateException("Symbolic execution interrupted", e);

        } catch (InvalidConfigurationException | SolverException | IOException e) {
            throw new IllegalStateException( "Symbolic execution failed", e);
        }
        return null;
    }
}
