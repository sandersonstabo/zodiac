#pragma once

#include <gmpxx.h>

#include <algorithm>
#include <bit>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace overlap {
using Sizes = std::vector<int>;
using Counts = std::vector<mpz_class>;

inline int pairs(int n) {
    return n * (n - 1) / 2;
}

inline Sizes sizes(std::string_view labels) {
    std::map<char, int> counts;
    for (auto c : labels) ++counts[c];
    Sizes sizes;
    for (auto [letter, n] : counts) sizes.push_back(n);
    std::ranges::sort(sizes, std::greater<>());
    return sizes;
}

inline int shared(std::string_view a, std::string_view b) {
    if (a.size() != b.size()) throw std::invalid_argument("Unequal sets");
    int total = 0;
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = i + 1; j < a.size(); ++j) total += a[i] == a[j] && b[i] == b[j];
    return total;
}

inline mpz_class factorial(int n) {
    mpz_class f;
    mpz_fac_ui(f.get_mpz_t(), n);
    return f;
}

inline mpz_class choose(int n, int k) {
    if (n < 0 || k < 0 || k > n) return 0;
    mpz_class result;
    mpz_bin_uiui(result.get_mpz_t(), n, k);
    return result;
}

inline Counts covered(int population, int disjoint, int sample) {
    if (population < 2 * disjoint || disjoint < 0 || sample < 0 || sample > population)
        throw std::invalid_argument("Bad population");
    Counts result(disjoint + 1);
    for (int i = 0; i <= disjoint; ++i)
        for (int j = 0; j <= disjoint - i; ++j)
            result[i] += choose(disjoint, i) * choose(disjoint - i, j) * (mpz_class(1) << j)
                       * choose(population - 2 * disjoint, sample - 2 * i - j);
    return result;
}

inline Counts stratified(Sizes const& strata, Sizes const& selected, Sizes const& endpoints) {
    if (selected.size() != strata.size() || endpoints.size() % 2 || endpoints.size() > 40)
        throw std::invalid_argument("Invalid strata");
    int n = endpoints.size() / 2;
    Counts result(n + 1);
    for (unsigned mask = 0; mask < (1U << n); ++mask) {
        auto used = Sizes(strata.size());
        int count = std::popcount(mask);
        for (int i = 0; i < n; ++i)
            if ((mask >> i) & 1U) {
                ++used.at(endpoints[2 * i]);
                ++used.at(endpoints[2 * i + 1]);
            }
        mpz_class total = 1;
        for (size_t i = 0; i < strata.size(); ++i)
            total *= choose(strata[i] - used[i], selected[i] - used[i]);
        for (int i = 0; i <= count; ++i)
            result[i] += total * choose(count, i) * ((count - i) % 2 ? -1 : 1);
    }
    return result;
}

class Distribution {
    int cap;
    Sizes rows;
    std::vector<std::map<Sizes, Counts>> memo;

    Counts const& fill(size_t index, Sizes const& columns) {
        auto [it, fresh] = memo[index].try_emplace(columns, cap + 1);
        auto& total = it->second;
        if (!fresh) return total;
        if (index == rows.size() || rows[index] <= 1) {
            total[0] = factorial(std::accumulate(columns.begin(), columns.end(), 0));
            return total;
        }
        auto selection = columns;
        auto allocate = [&](auto&& self, size_t first, int left, int cost, mpz_class const& weight) -> void {
            if (!left) {
                auto reduced = selection;
                std::erase(reduced, 0);
                std::ranges::sort(reduced, std::greater<>());
                auto const& sub = fill(index + 1, reduced);
                for (int k = 0; k + cost <= cap; ++k) total[k + cost] += weight * sub[k];
                return;
            }
            for (size_t j = first; j < columns.size(); ++j) {
                int count = columns[j];
                mpz_class choices = 1;
                for (int u = 1; u <= std::min(count, left) && cost + pairs(u) <= cap; ++u) {
                    choices *= count - u + 1;
                    choices /= u;
                    selection[j] = count - u;
                    self(self, j + 1, left - u, cost + pairs(u), weight * choices);
                }
                selection[j] = count;
            }
        };
        allocate(allocate, 0, rows[index], 0, factorial(rows[index]));
        return total;
    }

public:
    Distribution(std::string_view a, int limit) : cap(limit), rows(sizes(a)), memo(rows.size() + 1) {
        if (cap < 0) throw std::invalid_argument("Negative bound");
    }

    Counts histogram(std::string_view b) {
        if (int(b.size()) != std::accumulate(rows.begin(), rows.end(), 0))
            throw std::invalid_argument("Size mismatch");
        return fill(0, sizes(b));
    }
};
}
