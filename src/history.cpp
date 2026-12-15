#include "history.hpp"

#include <iostream>

namespace {
void controls(std::string const& x, std::string const& y, history::Catalog const& pools,
              history::Strings const& right) {
    std::map<std::string, std::vector<std::string>> sets{{"capitals", history::placements(y)},
                                                        {"permutations", history::permutations()}};
    std::ifstream input("research/results/gaps.tsv");
    std::string label;
    int width;
    while (input >> label >> width) sets["spacings"].push_back(label);
    if (!input.eof()) throw std::invalid_argument("Missing spacings");
    std::cout << "group\tunit\tplacements\tmeasure\tobserved\tat_least\ttotal\tmaximum\n";
    for (auto const& [name, words] : pools) {
        auto strict = history::strict(x, words);
        if (strict.empty()) continue;
        for (bool unique : {false, true}) {
            history::Index index(x, strict, unique);
            auto actual = index.assess(y, right, coupling::shared);
            for (auto const& [layout, cases] : sets) {
                history::Counts counts{}, maximum{};
                for (auto const& code : cases) {
                    auto test = index.assess(y, right, code);
                    for (size_t j = 0; j < counts.size(); ++j) {
                        counts[j] += test[j] >= actual[j];
                        maximum[j] = std::max(maximum[j], test[j]);
                    }
                }
                constexpr std::array measures{"exact", "within_one", "without_crosshair", "distinct_long"};
                for (size_t j = 0; j < counts.size(); ++j)
                    std::cout << name << '\t' << (unique ? "signature" : "text") << '\t' << layout << '\t'
                              << measures[j] << '\t' << actual[j] << '\t' << counts[j] << '\t' << cases.size()
                              << '\t' << maximum[j] << '\n';
            }
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 1;
    std::string dir(argv[1]);
    auto pools = history::short_sets(dir);
    auto right = history::select(dir + "/direct.tsv", 1, 32, 0);
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    if (argc == 3) {
        if (std::string_view(argv[2]) != "--controls") return 1;
        controls(x, y, pools, history::strict(y, right));
        return 0;
    }
    std::cout << "route\tgroup\tshort_texts\tlong_texts\texact\tone\ttwo\tmore\n";
    for (auto const& method : routes::family()) {
        auto a = in_order(x, method.short_side), b = in_order(y, method.long_side);
        for (auto const& [label, guesses] : pools) {
            auto results = history::joint(a, b, guesses, right);
            std::cout << method.name << '\t' << label << '\t' << guesses.size() << '\t' << right.size();
            for (auto count : results) std::cout << '\t' << count;
            std::cout << '\n';
        }
    }
}
