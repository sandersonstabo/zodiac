#include "pattern.hpp"
#include <array>
#include <iostream>
#include <ranges>
#include <cstdint>

struct Score {
    size_t total = 0, narrow = 0, spacing = 0, both = 0, undirected = 0;

    void add(bool close, bool directed, bool either) {
        ++total;
        narrow += close;
        spacing += directed;
        both += close && directed;
        undirected += close && either;
    }

    void print(std::string_view label) const {
        std::cout << label << '\t' << total << '\t' << narrow << '\t' << spacing << '\t' << both << '\t' << undirected << '\n';
    }
};

int main() {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    std::string shared = "AEM[z";
    std::vector<int> singles;
    std::vector<std::pair<int, int>> arcs[2];
    for (size_t i = 0; i < y.symbols.size(); ++i)
        if (std::ranges::count(y.symbols, y.symbols[i]) == 1) singles.push_back(static_cast<int>(i));
    for (size_t gap = 1; gap <= 2; ++gap) {
        for (size_t i = gap; i < x.symbols.size(); ++i) {
            auto a = shared.find(x.symbols[i-gap]), b = shared.find(x.symbols[i]);
            if (a < shared.size() && b < shared.size() && a != b) arcs[gap-1].emplace_back(a, b);
        }
    }

    Score all, classes, fixed;
    std::array<int, 5> locations{};
    auto evaluate = [&] {
        auto [lo, hi] = std::ranges::minmax(locations | std::views::transform([](int i) { return i % 17; }));
        bool narrow = hi - lo < 5;
        bool direct = true, either = true;
        for (int gap = 1; gap <= 2; ++gap) {
            bool forward = false, reverse = false;
            for (auto [a, b] : arcs[gap-1]) {
                int distance = locations[b] - locations[a];
                forward |= distance == gap;
                reverse |= distance == -gap;
            }
            direct &= forward;
            either &= forward || reverse;
        }
        all.add(narrow, direct, either);
        for (size_t i = 0; i < locations.size(); ++i) {
            auto sign = y.symbols[locations[i]];
            if ((sign >= 'A' && sign <= 'Z') != (i < 3)) return;
        }
        classes.add(narrow, direct, either);
        if (y.symbols[locations[3]] != '[' || y.symbols[locations[4]] != 'z') return;
        fixed.add(narrow, direct, either);
        if (direct) {
            for (auto i : locations) std::cerr << y.symbols[i];
            std::cerr << '\t' << hi - lo + 1 << '\n';
        }
    };
    auto visit = [&](auto&& self, size_t depth, uint64_t used) -> void {
        if (depth == locations.size()) return evaluate();
        for (int i : singles) {
            auto bit = uint64_t{1} << i;
            if (used & bit) continue;
            locations[depth] = i;
            self(self, depth + 1, used | bit);
        }
    };
    visit(visit, 0, 0);
    std::cout << "pool\ttotal\tspan_at_most_five\tboth_gaps\tjoint\tjoint_either_direction\n";
    all.print("singletons");
    classes.print("case");
    fixed.print("fixed");
}
