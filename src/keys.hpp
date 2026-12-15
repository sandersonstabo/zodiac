#pragma once

#include "rotation.hpp"
#include <gmpxx.h>

struct KeyCount {
    size_t partitions = 0;
    mpz_class keys = 0;
};

inline KeyCount count_keys(std::string_view first, std::string_view second, unsigned letters, Rule rule = Rule::SameOrder) {
    auto alphabet = Pattern(std::string(first) + std::string(second)).distinct;
    std::string core, single;
    for (char sign : alphabet) {
        bool alone = first.find(sign) == std::string_view::npos && std::ranges::count(second, sign) == 1;
        (alone ? single : core) += sign;
    }
    if (single.size() > 63) throw std::length_error("Too many singleton signs");
    Partitions partitions(core, first, second, rule);
    std::vector<uint64_t> excluded(1u << core.size());
    for (size_t i = 1; i < excluded.size(); ++i) {
        auto group = subset(core, i);
        if (!compatible(group, first, second, rule)) continue;
        for (size_t s = 0; s < single.size(); ++s)
            if (!compatible(group + single[s], first, second, rule)) excluded[i] |= uint64_t{1} << s;
    }

    KeyCount result;
    partitions.each([&](auto const& groups) {
        ++result.partitions;
        if (groups.size() > letters) return;
        std::array<unsigned, 64> unavailable{};
        mpz_class choices = 1;
        unsigned remaining = letters;
        for (auto group : groups) {
            choices *= remaining--;
            for (auto mask = excluded[group]; mask; mask &= mask - 1)
                ++unavailable[std::countr_zero(mask)];
        }
        for (size_t i = 0; i < single.size(); ++i) choices *= letters - unavailable[i];
        result.keys += choices;
    });
    return result;
}
