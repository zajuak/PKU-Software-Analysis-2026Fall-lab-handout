package pku;

final class CombinedSolver {

    CourseResult solve() {
        PointerSolver pointers = new PointerSolver();
        pointers.solve();

        TrivialSolver previousSigns = null;

        while (true) {
            // 根据上一轮指向结果重新计算符号状态。
            TrivialSolver signs = new TrivialSolver(pointers);
            CourseResult signResult = signs.solve();

            // 根据本轮符号结果重新建立指向约束。
            PointerSolver nextPointers = new PointerSolver(signs);
            CourseResult pointerResult = nextPointers.solve();

            boolean stable = previousSigns != null && signs.sameResultAs(previousSigns) && nextPointers.sameResultAs(pointers);

            if (stable) {
                signResult.mergeFrom(pointerResult);
                return signResult;
            }

            previousSigns = signs;
            pointers = nextPointers;
        }
    }
}