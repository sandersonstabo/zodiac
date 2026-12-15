#include "shape.hpp"
#include "history.hpp"

#include <iostream>

int main() {
    auto x = read_pattern("z13").symbols;
    auto forms = history::select("research/history/forms.tsv", 1, 13, 0);
    auto filtered = history::select("research/history/filtered.tsv", 0, 13, 0);
    std::vector<shape::PatternId> direct{shape::profile(x).value()}, affine;
    for (int step = 1; step <= 12; ++step) {
        for (int shift = 0; shift < 13; ++shift) {
            auto order = routes::stride(13, step, shift);
            affine.push_back(shape::profile(in_order(x, order)).value());
        }
    }
    std::cout << "moves\tstarting_orders\tdistance\tpatterns\tcumulative\tforms\tfiltered\n";
    for (auto move : {shape::Move::Adjacent, shape::Move::Any}) {
        for (bool flexible : {false, true}) {
            shape::Distances search(flexible ? affine : direct, move);
            if (search.size() != 900900) throw std::logic_error("Incomplete graph");
            size_t cumulative = 0;
            for (size_t cost = 0; cost < search.counts.size(); ++cost) {
                auto count = [&](history::Strings const& list) {
                    return std::ranges::count_if(list, [&](auto const& word) {
                        auto id = shape::profile(word);
                        return id && search.distance(*id) == static_cast<int>(cost);
                    });
                };
                cumulative += search.counts[cost];
                std::cout << (move == shape::Move::Adjacent ? "neighbors" : "arbitrary") << '\t'
                          << (flexible ? "affine" : "direct") << '\t' << cost << '\t' << search.counts[cost]
                          << '\t' << cumulative << '\t' << count(forms) << '\t' << count(filtered) << '\n';
            }
            std::cout.flush();
        }
    }
}
