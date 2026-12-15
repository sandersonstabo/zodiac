#pragma once

#include "keys.hpp"
#include <map>
#include <variant>

struct Options {
    unsigned unused, n, k;
    auto operator<=>(Options const&) const = default;

    unsigned count() const {
        if (!unused) return 0;
        return unused * (unused - 1 + n) * k;
    }
};

enum class Rejection { Substitution, Rotation, Shared };

using Assessment = std::variant<Rejection, Options>;

inline Assessment assess(Pattern const& x, Pattern const& y, std::string_view reading) {
    if (!y.matches(reading)) return Rejection::Substitution;
    std::array<std::string, 26> groups;
    for (char sign : y.distinct)
        groups.at(reading.at(y.symbols.find(sign)) - 'A') += sign;
    for (auto const& group : groups)
        if (!rotations_fit(group, "", y.symbols)) return Rejection::Rotation;
    Options result{};
    for (auto const& group : groups) {
        if (group.empty()) {
            ++result.unused;
            ++result.k;
            continue;
        }
        if (!rotations_fit(group, x.symbols, y.symbols)) return Rejection::Shared;
        result.n += rotations_fit(group + 'N', x.symbols, y.symbols);
        result.k += rotations_fit(group + 'K', x.symbols, y.symbols);
    }
    result.k = result.unused ? result.k - 1 : 0;
    return result;
}

struct State {
    unsigned used, n_mask, k_mask;
    auto operator<=>(State const&) const = default;
};

using Distribution = std::map<Options, mpz_class>;

inline Distribution completions(Pattern const& x, Pattern const& y) {
    std::string core, single;
    for (auto sign : y.distinct) {
        bool alone = x.symbols.find(sign) == std::string::npos && std::ranges::count(y.symbols, sign) == 1;
        (alone ? single : core) += sign;
    }
    Distribution totals;
    Partitions(core, x.symbols, y.symbols).each([&](auto const& blocks) {
        std::vector<std::string> groups;
        State start{};
        mpz_class ways = 1;
        for (auto mask : blocks) {
            auto group = subset(core, mask);
            unsigned bit = 1u << start.used;
            if (rotations_fit(group + 'N', x.symbols, y.symbols)) start.n_mask |= bit;
            if (rotations_fit(group + 'K', x.symbols, y.symbols)) start.k_mask |= bit;
            ways *= 26 - start.used++;
            groups.push_back(group);
        }
        std::map<State, mpz_class> paths{{start, ways}};
        for (char sign : single) {
            std::map<State, mpz_class> next;
            unsigned accepts = 0, keeps_k = 0;
            for (unsigned i = 0; i < start.used; ++i) {
                auto extended = groups[i] + sign;
                if (rotations_fit(extended, x.symbols, y.symbols)) accepts |= 1u << i;
                if (rotations_fit(extended + 'K', x.symbols, y.symbols)) keeps_k |= 1u << i;
            }
            for (auto const& [state, count] : paths) {
                auto [used, n, k] = state;
                if (used < 26) next[{used + 1, n, k}] += count * (26 - used);
                unsigned same = used - start.used;
                for (unsigned rest = accepts; rest; rest &= rest - 1) {
                    unsigned bit = rest & (0u - rest);
                    State joined{used, n & ~bit, k & (~bit | keeps_k)};
                    if (joined == state) ++same;
                    else next[joined] += count;
                }
                if (same) next[state] += count * same;
            }
            paths.swap(next);
        }
        for (auto const& [state, count] : paths) {
            auto [used, n, k] = state;
            unsigned available = 26 - start.used + std::popcount(k);
            totals[{26 - used, static_cast<unsigned>(std::popcount(n)), used < 26 ? available - 1 : 0}] += count;
        }
    });
    return totals;
}
