package pku;

import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.World;
import pascal.taie.ir.stmt.Invoke;

/** Whole-project entry. Students own the analysis design inside this package. */
public class CourseAnalysis extends ProgramAnalysis<CourseResult> {
    public static final String ID = "pku-course";

    public CourseAnalysis(AnalysisConfig config) {
        super(config);
    }

    @Override
    public CourseResult analyze() {
        boolean hasPointerQuery = false;
        for (var stmt : World.get().getMainMethod().getIR()) {
            if (stmt instanceof Invoke call && call.getMethodRef().getDeclaringClass().getName() .equals("benchmark.internal.Benchmark") && call.getMethodRef().getName().equals("test")) {
                hasPointerQuery = true;
                break;
            }
        }

        CourseResult result;

        if (hasPointerQuery) {
            result = new PointerSolver().solve();
        } else {
            result = new TrivialSolver().solve();
        }
        result.write();
        return result;
    }
}
