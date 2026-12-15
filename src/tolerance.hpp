#pragma once

#include "evidence.hpp"
#include <gmpxx.h>
#include <numeric>

using Totals = std::array<mpz_class, 3>;
using Frequencies = std::array<uint64_t, 3>;
using CostsBySubset = std::array<unsigned, 4>;

inline unsigned break_count(std::string_view signs, std::string_view a, std::string_view b) {
    Cycle cycle;
    for (auto text : {a, b}) {
        char last = 0;
        for (char c : text) {
            if (signs.find(c) == std::string_view::npos) continue;
            cycle.add(c, last);
            last = c;
        }
    }
    return cycle.exceptions(2);
}

struct Runs {
    std::string core, representatives;
    std::vector<unsigned> lengths;

    Runs(Pattern const& x, Pattern const& y) {
        bool in_run = false;
        for (char c : y.symbols) {
            if (x.symbols.find(c) != std::string::npos || std::ranges::count(y.symbols, c) > 1) {
                if (core.find(c) == std::string::npos) core += c;
                in_run = false;
            } else {
                if (!in_run) {
                    representatives += c;
                    lengths.push_back(0);
                }
                ++lengths.back();
                in_run = true;
            }
        }
        if (core.size() > 8 || lengths.size() > 6) throw std::length_error("Too many groups or runs");
    }
};

struct CostTable {
    struct Entry {
        unsigned alone;
        CostsBySubset shared;
    };

    std::vector<std::vector<Entry>> values;

    CostTable(Pattern const& x, Pattern const& y, Runs const& runs) : values(1u << runs.core.size()) {
        for (unsigned i = 1; i < values.size(); ++i) {
            auto group = subset(runs.core, i);
            for (unsigned j = 0; j < (1u << runs.lengths.size()); ++j) {
                auto signs = group + subset(runs.representatives, j);
                Entry cost{};
                cost.alone = break_count(signs, "", y.symbols);
                for (unsigned k = 0; k < 4; ++k)
                    cost.shared[k] = break_count(signs + subset("N0", k), x.symbols, y.symbols);
                values[i].push_back(cost);
            }
        }
    }
};

inline mpz_class arrangements(unsigned open, unsigned required, unsigned length) {
    mpz_class total = 0;
    for (unsigned j = 0; j <= required; ++j) {
        mpz_class choices, power;
        mpz_bin_uiui(choices.get_mpz_t(), required, j);
        mpz_ui_pow_ui(power.get_mpz_t(), open + j, length);
        if ((required - j) % 2) total -= choices * power;
        else total += choices * power;
    }
    return total;
}

struct RunPolynomial {
    std::vector<unsigned> increment, full;
    std::vector<mpz_class> weight;

    RunPolynomial(std::vector<unsigned> const& lengths, unsigned groups, unsigned letters) :
        increment(1u << lengths.size()), full(1), weight(1, 1) {
        if (groups > letters || lengths.size() > 6 || groups > 8)
            throw std::invalid_argument("Invalid occupancy dimensions");
        for (size_t i = 0; i < lengths.size(); ++i) {
            unsigned width = static_cast<unsigned>(full.size());
            unsigned limit = std::min(lengths[i], groups);
            for (unsigned mask = 0; mask < increment.size(); ++mask)
                if (mask & (1u << i)) increment[mask] += width;
            full.resize(width * (limit + 1));
            weight.resize(full.size());
            for (unsigned n = limit; n > 0; --n) {
                auto choices = arrangements(letters - groups, n, lengths[i]);
                for (unsigned j = 0; j < width; ++j) {
                    auto at = n * width + j;
                    full[at] = full[j] | (n == limit ? (1u << i) : 0);
                    weight[at] = weight[j] * choices;
                }
            }
            auto outside = arrangements(letters - groups, 0, lengths[i]);
            for (unsigned j = 0; j < width; ++j) weight[j] *= outside;
        }
        for (unsigned i = 0; i < groups; ++i)
            for (auto& w : weight) w *= letters - i;
    }

    Totals count(std::vector<uint32_t> const& blocks, CostTable const& table, bool shared) const {
        std::vector<Frequencies> coefficients(full.size()), next(full.size());
        coefficients[0][0] = 1;
        for (auto b : blocks) {
            auto const& options = table.values.at(b);
            std::ranges::fill(next, Frequencies{});
            bool any = false;
            for (size_t i = 0; i < full.size(); ++i) {
                auto const& f = coefficients[i];
                if (!(f[0] | f[1] | f[2])) continue;
                unsigned available = static_cast<unsigned>(increment.size() - 1) & ~full[i];
                for (unsigned mask = available; ; mask = (mask - 1) & available) {
                    auto cost = shared ? options[mask].shared[0] : options[mask].alone;
                    auto& term = next[i + increment[mask]];
                    for (unsigned j = 0; j + cost < 3; ++j) {
                        term[j + cost] += f[j];
                        any |= f[j] != 0;
                    }
                    if (!mask) break;
                }
            }
            if (!any) return {};
            coefficients.swap(next);
        }
        Totals result{};
        for (size_t i = 0; i < full.size(); ++i)
            for (unsigned j = 0; j < 3; ++j)
                if (coefficients[i][j]) result[j] += weight[i] * coefficients[i][j];
        return result;
    }
};

inline CostsBySubset distribute(CostsBySubset a, CostsBySubset b) {
    CostsBySubset result{};
    result.fill(3);
    for (unsigned m = 0; m < 4; ++m)
        for (unsigned n = 0; n < 4; ++n)
            if (!(m & n)) result[m | n] = std::min(result[m | n], a[m] + b[n]);
    return result;
}

struct Boundary {
    std::array<std::array<uint64_t, 27>, 22> partitions{};
    std::array<std::array<uint64_t, 4>, 4> shifts{};
    CostsBySubset outside{}, unused{};

    Boundary(Pattern const& x, Pattern const& y, Runs const& runs) {
        if (runs.core.size() != 8 || std::accumulate(runs.lengths.begin(), runs.lengths.end(), 0u) != 21)
            throw std::invalid_argument("Expected the canonical Z32 layout");
        partitions[0][0] = 1;
        for (unsigned i = 1; i <= 21; ++i)
            for (unsigned j = std::max(1, static_cast<int>(i) - 4); j <= i; ++j)
                partitions[i][j] = partitions[i-1][j-1] + j * partitions[i-1][j];
        for (unsigned j = 0; j < 4; ++j) {
            auto extra = subset("N0", j);
            auto occupied = break_count(extra + runs.representatives.front(), x.symbols, y.symbols);
            outside[j] = occupied;
            unused[j] = break_count(extra, x.symbols, y.symbols);
        }
        outside = distribute(outside, outside);
    }

    void count(std::vector<uint32_t> const& blocks, Runs const& runs, CostTable const& table) {
        unsigned groups = static_cast<unsigned>(blocks.size());
        if (groups < 4) return;
        std::array<unsigned, 8> masks{};
        auto left = runs.lengths;
        auto visit = [&](auto&& self, unsigned index, unsigned assigned, uint64_t multiplicity) -> void {
            CostsBySubset costs = outside;
            for (unsigned i = 0; i < groups; ++i)
                costs = distribute(costs, table.values[blocks[i]][masks[i]].shared);
            for (unsigned free = 0; free <= 1; ++free) {
                auto extensions = free ? distribute(costs, unused) : costs;
                auto count = partitions[21 - assigned][26 - groups - free] * multiplicity;
                shifts[extensions[0]][extensions[3]] += count;
            }
            if (assigned == groups - 4) return;
            for (unsigned cell = index; cell < groups * left.size(); ++cell) {
                auto i = cell / left.size();
                auto run = cell % left.size();
                unsigned n = left[run];
                if (!n) continue;
                unsigned bit = 1u << run;
                masks[i] |= bit;
                uint64_t choices = 1;
                for (unsigned k = 1; k <= std::min(n, groups - 4 - assigned); ++k) {
                    choices = choices * (n - k + 1) / k;
                    left[run] = n - k;
                    self(self, cell + 1, assigned + k, multiplicity * choices);
                }
                masks[i] ^= bit;
                left[run] = n;
            }
        };
        visit(visit, 0, 0, 1);
    }
};
