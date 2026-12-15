#pragma once

#include "pattern.hpp"
#include <array>
#include <bit>
#include <cstdint>

struct Links {
    std::array<unsigned char, 256> next{}, previous{};

    bool add(unsigned char a, unsigned char b) {
        if ((next[a] && next[a] != b) || (previous[b] && previous[b] != a)) return false;
        next[a] = b;
        previous[b] = a;
        return true;
    }

    bool completable(std::string_view signs) const {
        for (unsigned char start : signs) {
            auto current = start;
            for (size_t step = 1; step < signs.size(); ++step) {
                current = next[current];
                if (!current) break;
                if (current == start) return false;
            }
        }
        return true;
    }
};

inline bool rotations_fit(std::string_view signs, std::string_view first, std::string_view second) {
    Links links;
    for (auto text : {first, second}) {
        char last = 0;
        for (char sign : text) {
            if (signs.find(sign) == std::string_view::npos) continue;
            if (last && !links.add(last, sign)) return false;
            last = sign;
        }
    }
    return links.completable(signs);
}

struct Constraints {
    std::string alphabet;
    std::vector<std::string> conflicts;

    Constraints(std::string_view x, std::string_view y) : alphabet(Pattern(std::string(x) + std::string(y)).distinct) {
        for (size_t i = 0; i < alphabet.size(); ++i)
            for (size_t j = i + 1; j < alphabet.size(); ++j) {
                std::string pair{alphabet[i], alphabet[j]};
                if (!rotations_fit(pair, x, y)) conflicts.push_back(pair);
            }
        for (size_t i = 0; i < alphabet.size(); ++i)
            for (size_t j = i + 1; j < alphabet.size(); ++j)
                for (size_t k = j + 1; k < alphabet.size(); ++k) {
                    std::string triple{alphabet[i], alphabet[j], alphabet[k]};
                    if (!rotations_fit(triple, x, y) && allows(triple)) conflicts.push_back(triple);
                }
    }

    bool allows(std::string_view group) const {
        return std::ranges::none_of(conflicts, [&](auto const& edge) {
            return std::ranges::all_of(edge, [&](char sign) { return group.find(sign) != std::string_view::npos; });
        });
    }
};

inline std::string subset(std::string_view alphabet, uint32_t mask) {
    std::string group;
    while (mask) {
        group += alphabet.at(std::countr_zero(mask));
        mask &= mask - 1;
    }
    return group;
}

enum class Rule { SeparatePools, SeparateOrders, SameOrder, Reordered };

inline bool balanced_counts(std::string_view signs, std::string_view message) {
    size_t low = message.size(), high = 0;
    for (char sign : signs) {
        auto n = static_cast<size_t>(std::ranges::count(message, sign));
        low = std::min(low, n);
        high = std::max(high, n);
    }
    return high <= low + 1;
}

inline bool compatible(std::string_view signs, std::string_view x, std::string_view y, Rule rule) {
    if (rule == Rule::SameOrder) return rotations_fit(signs, x, y);
    if (rule == Rule::Reordered) return balanced_counts(signs, x) && balanced_counts(signs, y);
    auto fits = [&](std::string_view message) {
        if (rule == Rule::SeparateOrders) return rotations_fit(signs, message, "");
        std::string used;
        for (char sign : signs)
            if (message.find(sign) != std::string_view::npos) used += sign;
        return rotations_fit(used, message, "");
    };
    return fits(x) && fits(y);
}

class Partitions {
    std::vector<char> allowed;

    template<class Visit>
    void split(uint32_t left, std::vector<uint32_t>& groups, Visit& emit) const {
        if (!left) {
            emit(groups);
            return;
        }
        auto first = left & (0u - left);
        for (auto block = left; block; block = (block - 1) & left) {
            if (!(block & first) || !allowed[block]) continue;
            groups.push_back(block);
            split(left ^ block, groups, emit);
            groups.pop_back();
        }
    }

public:
    Partitions(std::string_view alphabet, std::string_view x, std::string_view y, Rule rule = Rule::SameOrder) {
        if (alphabet.size() > 16) throw std::length_error("Too many core signs");
        allowed.resize(1u << alphabet.size());
        for (size_t mask = 1; mask < allowed.size(); ++mask)
            allowed[mask] = compatible(subset(alphabet, mask), x, y, rule);
    }

    template<class Visit>
    void each(Visit emit) const {
        std::vector<uint32_t> groups;
        split(static_cast<uint32_t>(allowed.size() - 1), groups, emit);
    }

    size_t count() const {
        size_t result = 0;
        each([&](auto const&) { ++result; });
        return result;
    }
};
