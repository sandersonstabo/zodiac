#include "../src/evidence.hpp"
#include <cassert>
#include <random>

unsigned min_cost(std::string a, std::string b, std::string const& unused = {}) {
    auto order = Pattern(a + b).distinct + unused;
    std::ranges::sort(order);
    unsigned best = 3;
    do {
        unsigned cost = 0;
        for (auto const& message : {a, b}) {
            for (size_t i = 1; i < message.size(); ++i) {
                auto expected = order[(order.find(message[i-1]) + 1) % order.size()];
                cost += expected != message[i];
            }
        }
        best = std::min(best, cost);
    } while (std::next_permutation(order.begin() + 1, order.end()));
    return best;
}

int main() {
    std::mt19937 generator(408);
    for (int trial = 0; trial < 500; ++trial) {
        std::string a, b;
        for (int i = 0; i < 9; ++i) {
            auto& message = i < 4 ? a : b;
            message += static_cast<char>('A' + generator() % 6);
        }
        Observation observation;
        observation.read(a, std::string(a.size(), 'E'));
        observation.read(b, std::string(b.size(), 'E'));
        assert(observation.exceptions() == min_cost(a, b));
        std::array<int, 26> capacity{};
        auto& e = capacity['E' - 'A'];
        e = static_cast<int>(Pattern(a + b).distinct.size());
        assert(observation.constrained(capacity) == min_cost(a, b));
        --e;
        assert(!observation.constrained(capacity));
        e += 3;
        assert(observation.constrained(capacity) == min_cost(a, b, "XY"));
    }
    Observation independent;
    independent.read("ABACDC", "EEETTT");
    independent.read("AC", "ET");
    assert(independent.exceptions() == 0);
    Observation repeated;
    repeated.read("AAACCC", "EEETTT");
    repeated.read("BD", "ET");
    assert(repeated.exceptions() == 3);
    assert(!balanced_counts(repeated.cycles[4].signs, "AAACCC"));
}
