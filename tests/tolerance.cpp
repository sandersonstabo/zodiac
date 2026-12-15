#include "../src/tolerance.hpp"
#include "../src/reverse.hpp"
#include <cassert>
#include <random>

void check_runs(std::string_view first, std::string_view second, unsigned alphabet) {
    Pattern x(first), y(second);
    Runs runs(x, y);
    CostTable table(x, y, runs);
    std::array<Totals, 2> observed{}, reference{};
    Partitions(runs.core, "", "").each([&](auto const& groups) {
        if (groups.size() > alphabet) return;
        RunPolynomial polynomial(runs.lengths, static_cast<unsigned>(groups.size()), alphabet);
        for (unsigned shared = 0; shared < 2; ++shared) {
            auto values = polynomial.count(groups, table, shared);
            for (unsigned i = 0; i < 3; ++i) observed[shared][i] += values[i];
        }
    });
    uint64_t assignments = 1;
    for (size_t i = 0; i < y.distinct.size(); ++i) assignments *= alphabet;
    for (uint64_t trial = 0; trial < assignments; ++trial) {
        auto code = trial;
        std::array<char, 128> key{};
        for (unsigned char sign : y.distinct) {
            key[sign] = static_cast<char>('A' + code % alphabet);
            code /= alphabet;
        }
        std::string a, b, shared;
        for (unsigned char c : y.symbols) b += key[c];
        for (unsigned char c : x.symbols) {
            if (!key[c]) continue;
            a += key[c];
            shared += static_cast<char>(c);
        }
        Observation both;
        both.read(y.symbols, b);
        auto i = both.exceptions();
        if (i < 3) ++reference[0][i];
        both.read(shared, a);
        auto j = both.exceptions();
        if (j < 3) ++reference[1][j];
    }
    assert(observed == reference);
}

int main() {
    check_runs("ABAB", "rAstuBCDvA", 3);
    check_runs("zAEz", "XabzAECcXdCE", 3);
    check_runs("AEBEA", "ABcdExyzB", 4);
    check_runs("ADEED", "ABBADE", 4);
    check_runs("A", "BCADEFGAH", 2);
    auto x = read_pattern("z13"), y = read_pattern("z32");
    Runs runs(x, y);
    CostTable table(x, y, runs);
    Boundary boundary(x, y, runs);
    std::mt19937 gen(1970);
    auto signs = y.distinct;
    for (unsigned trial = 0; trial < 500; ++trial) {
        std::ranges::shuffle(signs, gen);
        auto labels = 25 + trial % 2;
        std::array<char, 128> key{};
        for (unsigned i = 0; i < signs.size(); ++i)
            key[static_cast<unsigned char>(signs[i])] = static_cast<char>('A' + (i < labels ? i : gen() % labels));
        std::string text;
        std::array<unsigned, 26> blocks{}, masks{};
        for (unsigned i = 0; i < runs.core.size(); ++i)
            blocks[key[static_cast<unsigned char>(runs.core[i])] - 'A'] |= 1u << i;
        int run = -1;
        for (unsigned char c : y.symbols) {
            text += key[c];
            if (runs.representatives.find(c) != std::string::npos) ++run;
            if (runs.core.find(c) == std::string::npos) masks[key[c] - 'A'] |= 1u << run;
        }
        auto costs = boundary.outside;
        for (unsigned i = 0; i < labels; ++i)
            if (blocks[i]) costs = distribute(costs, table.values[blocks[i]][masks[i]].shared);
        if (labels == 25) costs = distribute(costs, boundary.unused);
        Observation original;
        original.read(y.symbols, text);
        auto exact = completion_costs(x, original);
        auto first = std::ranges::find_if(exact, [](unsigned n) { return n > 0; });
        assert(costs[3] == first - exact.begin());
    }
}
