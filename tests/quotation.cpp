#include "../src/quotation.hpp"

#include <cassert>
#include <numeric>
#include <random>
#include <string>
#include <vector>

namespace {
int reference(std::string const& pattern, std::string const& text) {
    std::vector<int> previous(pattern.size() + 1), next(previous);
    std::iota(previous.begin(), previous.end(), 0);
    int best = previous.back();
    for (char c : text) {
        next[0] = 0;
        for (size_t j = 1; j <= pattern.size(); ++j)
            next[j] = std::min({next[j - 1] + 1, previous[j] + 1, previous[j - 1] + (pattern[j - 1] != c)});
        best = std::min(best, next.back());
        previous.swap(next);
    }
    return best;
}
}

int main() {
    std::mt19937 random(819);
    for (int i = 0; i < 2400; ++i) {
        int alphabet = 1 + random() % 26;
        std::string text(random() % 160, 'A'), pattern(i % 64 + 1, 'A');
        for (auto& c : text) c += random() % alphabet;
        for (auto& c : pattern) c += random() % alphabet;
        assert(quotation::Pattern(pattern).nearest(text) == reference(pattern, text));
    }
}
