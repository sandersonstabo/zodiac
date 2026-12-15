#include "placements.hpp"

#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto sets = history::short_sets(argv[1]);
    auto const& texts = sets.at("combined");
    auto index = placements::Index(x, texts);
    auto tests = placements::alternatives(y);
    std::cout << "grammar\tcomparison\tmetric\tobserved\tge\tcases\tmaximum\n";
    constexpr std::array metrics{"exact", "within_one", "drop_hook", "drop_z", "keys"};
    for (auto const& [family, words] : clues::language()) {
        if (family == "bare") continue;
        auto options = placements::candidates(y, words);
        auto actual = placements::score({y, coupling::shared}, index, options).measures();
        for (auto const& [group, choices] : tests) {
            std::array<uint64_t, 5> ge{}, high{};
            std::vector<std::string> cases(choices.begin(), choices.end());
            std::vector<placements::Stat> scores(cases.size());
            #pragma omp parallel for schedule(dynamic, 4)
            for (size_t i = 0; i < cases.size(); ++i) scores[i] = placements::score({y, cases[i]}, index, options);
            for (auto const& stat : scores) {
                auto measures = stat.measures();
                for (size_t i = 0; i < measures.size(); ++i) {
                    ge[i] += measures[i] >= actual[i];
                    high[i] = std::max(high[i], measures[i]);
                }
            }
            for (size_t i = 0; i < actual.size(); ++i)
                std::cout << family << '\t' << group << '\t' << metrics[i] << '\t' << actual[i] << '\t'
                          << ge[i] << '\t' << scores.size() << '\t' << high[i] << '\n';
        }
        for (char sign : std::string_view("[zE")) {
            auto shorter = placements::strip(texts, x.size(), x.find(sign));
            auto longer = placements::strip(words, y.size(), y.find(sign));
            clues::Pairing both(clues::Pool(x, shorter), clues::Pool(y, longer));
            std::cerr << family << '\t' << sign << '\t' << shorter.size() << '\t' << longer.size();
            for (auto n : both.pairs) std::cerr << '\t' << n;
            std::cerr << '\n';
        }
    }
}
