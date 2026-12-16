#include "anchors.hpp"
#include <iostream>

int main() {
    using namespace shortwords;
    using namespace shortwords::anchors;
    Thresholds engine(units::actual());
    engine.build();
    Region shared("common",engine.layout.x,engine.layout.y);
    Profile ledger;
    #pragma omp parallel
    {
        Profile local;
        #pragma omp for schedule(dynamic,128)
        for (unsigned i = 0; i<sequenceCount; ++i) {
            auto v = letters(i);
            shared.each(v,[&](Domain const& d) {
                engine.each(v,d,[&](Domain const& part, unsigned cost) { local.at(cost).add(v,part); });
            });
        }
        #pragma omp critical
        for (unsigned j = 0; j<ledger.size(); ++j) ledger[j].combine(local[j]);
    }
    std::cout << "target\tunits";
    for (unsigned j = 0; j<=13; ++j) std::cout << "\td" << j;
    std::cout << '\n';
    Count full = 0;
    for (unsigned j = 0; j<ledger.size(); ++j) {
        auto const& row = ledger[j];
        Count sum = std::accumulate(row.anchors.begin(),row.anchors.end(),Count(0));
        full += sum;
        auto report = [&](std::string_view target, Curve const& counts) {
            if (std::accumulate(counts.begin(),counts.end(),Count(0))!=sum)
                throw std::logic_error("Missing readings in one histogram");
            std::cout << target << '\t' << j;
            for (auto n : counts) std::cout << '\t' << n;
            std::cout << '\n';
        };
        report("anchors",row.anchors);
        report("fixed",row.repeatedCells);
        auto fills = row.spellings();
        for (unsigned i = 0; i<fills.size(); ++i)
            report(std::string{char('A'+i/26),char('A'+i%26)},fills[i]);
    }
    if (full!=128970316800ll) throw std::logic_error("Incorrect population of short readings");
}
