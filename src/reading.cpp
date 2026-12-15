#include "reading.hpp"
#include "fit.hpp"

#include <map>
#include <iostream>

int main() {
    std::cout << "cipher\twidth\tmeasure\tcount\tfragments\n";
    for (std::string code : {"z408", "z340"}) {
        auto reading = read_solution(code);
        auto printed = read_pattern(code).symbols.substr(0, reading.size());
        for (size_t width : {13, 32}) {
            std::map<std::pair<std::string, int>, int> counts;
            for (size_t i = 0; i + width <= reading.size(); ++i) {
                auto f = reading.window(i, width);
                Repeats fit(f.cipher);
                auto aligned = std::inner_product(f.literal.begin(), f.literal.end(), f.aligned.begin(),
                                                  0, std::plus{}, std::not_equal_to{});
                ++counts[{"changes_without_gaps", aligned}];
                ++counts[{"changes_with_gaps", f.edits}];
                ++counts[{"conflicts_without_gaps", fit.changes(f.aligned)}];
                ++counts[{"minimum_edits", fit.with_gap(f.conventional)}];
                auto repeats = [](std::string const& text) { return static_cast<int>(Pattern(text).equalities.size()); };
                ++counts[{"repeat_constraints", repeats(f.cipher)}];
                ++counts[{"printed_constraints", repeats(printed.substr(i, width))}];
            }
            for (auto const& [key, number] : counts)
                std::cout << code << '\t' << width << '\t' << key.first << '\t' << key.second << '\t' << number << '\n';
        }
    }
}
