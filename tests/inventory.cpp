#include "../src/inventory.hpp"
#include <algorithm>
#include <cassert>
#include <random>

int main() {
    std::mt19937 random(1970);
    for (int trial = 0; trial < 500; ++trial) {
        Sizes sizes{};
        std::vector<size_t> capacities;
        for (int letter = 0; letter < 6; ++letter) {
            size_t count = 1 + random() % 4;
            ++sizes[count];
            capacities.push_back(count);
        }
        std::vector<Demand> groups;
        auto n = 1 + random() % 6;
        for (size_t i = 0; i < n; ++i) groups.push_back({1 + random() % 4, bool(random() % 2)});
        std::array<unsigned, 6> labels{0, 1, 2, 3, 4, 5};
        unsigned valid = 0;
        do {
            bool fit = true;
            for (size_t i = 0; i < n; ++i) {
                auto size = capacities[labels[i]];
                fit &= groups[i].closed ? size == groups[i].minimum : size >= groups[i].minimum;
            }
            valid += fit;
        } while (std::next_permutation(labels.begin(), labels.end()));
        for (size_t i = 2; i <= 6 - n; ++i) valid /= i;
        auto before = sizes;
        assert(assign(groups, 0, sizes) == valid);
        assert(before == sizes);
    }
}
