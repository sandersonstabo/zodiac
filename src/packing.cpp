#include "packing.hpp"
#include "history.hpp"
#include "shape.hpp"

#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::string dir(argv[1]);
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto candidates = history::short_sets(dir);
    candidates["published_forms"] = history::select("research/history/forms.tsv", 1, 13, 13);
    auto proposals = history::select(dir + "/direct.tsv", 1, 32, 0);
    std::cout << "group\tlong_key\tmeasure\tcost\tcount\n";
    for (auto const& proposal : history::strict(y, proposals)) {
        auto key = history::signature(y, proposal);
        for (auto const& [label, examples] : candidates) {
            std::map<std::pair<std::string, int>, int> counts;
            for (auto const& guess : examples) {
                auto cost = packing::distance(guess, key);
                ++counts[{"unrestricted", cost}];
                ++counts[{"ignore_crosshair", packing::distance(guess, key, 15)}];
                ++counts[{"ignore_hook", packing::distance(guess, key, 23)}];
                if (label != "published_forms" || !shape::profile(guess)) continue;
                int swaps = 13, neighbors = 100;
                for (auto const& text : shape::assignments(x, guess)) {
                    auto short_key = history::signature(x, text);
                    auto clashes = std::inner_product(key.begin(), key.end(), short_key.begin(), 0,
                                                      std::plus{}, std::not_equal_to{});
                    ++counts[{"assignments", clashes}];
                    swaps = std::min(swaps, shape::arbitrary(text, guess));
                    neighbors = std::min(neighbors, shape::adjacent(text, guess));
                }
                ++counts[{"minimum_swaps", swaps}];
                ++counts[{"minimum_neighbors", neighbors}];
            }
            for (auto const& [item, n] : counts)
                std::cout << label << '\t' << key << '\t' << item.first << '\t' << item.second << '\t' << n << '\n';
        }
    }
}
