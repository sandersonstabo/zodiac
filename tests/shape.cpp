#include "../src/shape.hpp"

#include <cassert>
#include <set>

int main() {
    auto signs = read_pattern("z13").symbols;
    auto start = shape::profile(signs).value();
    for (int i = 0; i < 13; ++i) {
        for (int j = i + 1; j < 13; ++j) {
            auto swapped = signs;
            std::swap(swapped[i], swapped[j]);
            assert(shape::swap(shape::decode(start), i, j) == shape::profile(swapped));
        }
    }
    std::string target = "ABCCCBDADEFGH";
    auto assigned = shape::assignments(signs, target);
    std::set<std::string> unique(assigned.begin(), assigned.end());
    assert(unique.size() == assigned.size());
    for (auto const& word : unique) {
        assert(shape::profile(word) == start);
        assert(std::is_permutation(word.begin(), word.end(), target.begin(), target.end()));
        assert(shape::adjacent(word, target) == shape::adjacent(target, word));
    }
    assert(shape::adjacent("AABC", "CBAA") == 5);
    assert(shape::arbitrary("AABC", "CBAA") == 2);
    assert(shape::arbitrary("ABC", "CAB") == 2);
}
