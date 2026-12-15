#include "linkage/relocate.hpp"
#include "pattern.hpp"

#include <iomanip>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 4 && argc != 6) return 1;
    int n = std::stoi(argv[3]);
    if (n < 1 || n > 3) return 1;
    auto m = linkage::model(argv[1], argv[2], n);
    auto y = read_pattern("z32").symbols;
    auto x = linkage::short_side(read_pattern("z13").symbols, m);
    x.normalize();
    linkage::density(x, m);
    auto permutations = linkage::Alignments(x, m.base);
    auto sets = linkage::triples(y);
    size_t first = argc == 6 ? std::stoul(argv[4]) : 0;
    size_t last = argc == 6 ? std::stoul(argv[5]) : sets.size();
    if (last > sets.size() || first >= last) return 1;
    std::cout << std::setprecision(14)
              << "sample\tspan\tindex\tlabels\tslice\twidth\twork\tnorm\tratio\td1\td2\td3\td4\td5\n";
    for (size_t index = first; index < last; ++index) {
        auto const& labels = sets[index];
        linkage::Strategy strategy(y, labels, m);
        auto table = strategy.compute(y, labels, m);
        auto norm = table.normalize();
        auto votes = permutations.evaluate(table);
        for (size_t j = 0; j < linkage::assignments.size(); ++j) {
            std::string order = "[z";
            for (int k : linkage::assignments[j]) order += labels[k + 2];
            double ratio = 0;
            for (auto const& row : votes) ratio += row[j];
            std::cout << argv[2] << '\t' << n << '\t' << index << '\t' << order << '\t'
                      << (strategy.sliced ? strategy.sliced : '-') << '\t' << strategy.order.width << '\t'
                      << strategy.order.work << '\t' << norm << '\t' << ratio;
            for (int k = 1; k <= 5; ++k) std::cout << '\t' << votes[k][j];
            std::cout << '\n';
        }
        std::cout.flush();
    }
}
