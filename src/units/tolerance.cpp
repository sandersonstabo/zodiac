#include "tolerance.hpp"
#include <iostream>

int main() {
    auto layout = units::actual();
    units::Forms forms(layout);
    std::cout << "changes\torder\ttrials\tconsistent\tunique\tretained\treadings\n";
    for (unsigned i = 0; i <= 13; ++i) {
        std::vector<units::Family> any;
        bool full = true;
        for (unsigned j = 0; j < 2; ++j) {
            auto stats = forms.generate(j,i);
            auto const& kept = stats.retained;
            auto n = units::union_count(layout,forms,kept);
            std::cout << i << (j ? "\treverse\t" : "\tforward\t") << stats.trials << '\t'
                << stats.consistent << '\t' << stats.unique << '\t' << kept.size() << '\t' << n << std::endl;
            any.insert(any.end(),kept.begin(),kept.end());
            full &= n == 128970316800;
        }
        std::cout << i << "\teither\t-\t-\t-\t" << any.size() << '\t'
            << units::union_count(layout,forms,any) << std::endl;
        if (full) break;
    }
    return std::cout ? 0 : 2;
}
