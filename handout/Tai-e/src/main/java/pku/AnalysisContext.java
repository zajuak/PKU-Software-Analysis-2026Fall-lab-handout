package pku;

import java.util.ArrayList;
import java.util.List;

import pascal.taie.ir.stmt.Invoke;

record AnalysisContext(List<Invoke> callSites) {

    static final AnalysisContext EMPTY = new AnalysisContext(List.of());

    AnalysisContext {
        callSites = List.copyOf(callSites);
    }
    AnalysisContext push(Invoke call) {
        return push(call, 3);
    }

    AnalysisContext push(Invoke call, int maxLength) {
        List<Invoke> sites = new ArrayList<>(callSites);
        sites.add(call);

        int start = Math.max(0, sites.size() - maxLength);

        return new AnalysisContext(sites.subList(start, sites.size()));
    }
}