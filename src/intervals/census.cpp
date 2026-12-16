#include "layout.hpp"
#include <iostream>

int main() {
    using namespace intervals;
    std::cout << "length\tconditions\tcount\t012\t021\t102\t120\t201\t210\tactual_order\n";
    for (auto const& name : {"z13","z32"}) {
        auto text = read_pattern(name).symbols;
        Facts actual(Layout::read(text));
        if (actual.flags!=tests-1) throw std::runtime_error("Unexpected criteria for recorded signs");
        Counts counts;
        enumerate(text.size(),[&](Layout const& item) { counts.add(Facts(item)); });
        for (unsigned j = 0; j<tests; ++j) {
            std::cout << text.size() << '\t' << j << '\t' << counts.all[j];
            for (unsigned index : {0,1,4,3,6,7}) std::cout << '\t' << counts.ways[j][index];
            std::cout << '\t' << counts.ways[j][actual.order] << '\n';
        }
    }
}
