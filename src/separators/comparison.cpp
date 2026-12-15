#include "load.hpp"
#include <iostream>

using namespace separators;

int main(int argc,char** argv) {
    if (argc != 2) return 2;
    std::cout << "model\tfirsts\tlasts\tpossible\tmatching\tlinked\tendpoints\tobserved\tsupport\n";
    for (auto const& sample : populations(argv[1])) {
        auto total = render(sample.total());
        enumerate([&](Matching const& links) {
            std::cout << sample.name << '\t' << sample.first.size() << '\t' << sample.last.size() << '\t' << total << '\t';
            for (auto [a,b] : links) std::cout << a+1 << '-' << b+1 << (links.back().first==a ? '\t' : ',');
            std::cout << cross(links) << '\t' << same_ends(links) << '\t' << (links==observed) << '\t'
                      << render(weight(sample,links)) << '\n';
        });
    }
}
