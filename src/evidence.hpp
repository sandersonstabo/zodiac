#pragma once

#include "rotation.hpp"
#include "solution.hpp"
#include <optional>
#include <ranges>

struct Transition {
    unsigned char from, to;
};

struct Cycle {
    std::string signs;
    std::vector<Transition> steps;

    void add(char sign, char last) {
        if (signs.find(sign) == std::string::npos) signs += sign;
        if (last) steps.push_back({static_cast<unsigned char>(last), static_cast<unsigned char>(sign)});
    }

    bool possible(size_t skip, size_t other) const {
        Links links;
        for (size_t i = 0; i < steps.size(); ++i) {
            if (i == skip || i == other) continue;
            auto [a, b] = steps[i];
            if (!links.add(a, b)) return false;
        }
        return links.completable(signs);
    }

    unsigned exceptions(unsigned limit) const {
        size_t count = steps.size();
        if (possible(count, count)) return 0;
        if (limit >= 1)
            for (size_t i = 0; i < count; ++i)
                if (possible(i, count)) return 1;
        if (limit >= 2)
            for (size_t i = 0; i < count; ++i)
                for (size_t j = i + 1; j < count; ++j)
                    if (possible(i, j)) return 2;
        return limit + 1;
    }
};

struct Observation {
    std::array<Cycle, 26> cycles;
    std::array<char, 128> key{};

    void read(std::string_view cipher, std::string_view plain) {
        std::array<char, 26> last{};
        if (plain.size() != cipher.size()) throw std::invalid_argument("Length mismatch");
        for (size_t i = 0; i < cipher.size(); ++i) {
            auto sign = static_cast<unsigned char>(cipher[i]);
            auto letter = plain[i];
            if (letter < 'A' || letter > 'Z' || sign < '!' || sign > '~') throw std::invalid_argument("Invalid sign or letter");
            if (key[sign] && key[sign] != letter) throw std::invalid_argument("Inconsistent key");
            key[sign] = letter;
            auto pos = letter - 'A';
            cycles[pos].add(cipher[i], last[pos]);
            last[pos] = cipher[i];
        }
    }

    unsigned exceptions() const {
        unsigned total = 0;
        for (auto const& cycle : cycles) {
            if (cycle.signs.size() <= 1) continue;
            total += cycle.exceptions(2 - total);
            if (total > 2) return 3;
        }
        return total;
    }

    std::optional<unsigned> constrained(Letters const& capacity) const {
        Observation full = *this;
        for (size_t i = 0; i < cycles.size(); ++i) {
            auto& signs = full.cycles[i].signs;
            if (std::cmp_greater(signs.size(), capacity[i])) return std::nullopt;
            if (!signs.empty() && std::cmp_less(signs.size(), capacity[i])) signs += char(1);
        }
        return full.exceptions();
    }

    bool balanced(std::string_view cipher) const {
        std::array<unsigned, 128> counts{};
        for (unsigned char sign : cipher) ++counts[sign];
        for (auto const& cycle : cycles) {
            if (cycle.signs.size() <= 1) continue;
            auto [low, high] = std::ranges::minmax(cycle.signs | std::views::transform([&](unsigned char c) { return counts[c]; }));
            if (high - low > 1) return false;
        }
        return true;
    }
};
