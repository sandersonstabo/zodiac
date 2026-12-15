#pragma once

#include "reuse.hpp"

namespace conditional {
struct Draw {
    std::array<uint8_t, 26> counts{};

    void add(char c) {
        if (c) ++counts.at(c - 'A');
    }
};

struct Tally {
    uint64_t combinations{};
    uint64_t assignments{};
    uint64_t higher{};
    uint64_t ties{};

    void record(int score, int original, uint64_t weight) {
        ++combinations;
        assignments += weight;
        if (score > original) higher += weight;
        if (score == original) ties += weight;
    }

    void join(Tally const& other) {
        combinations += other.combinations;
        assignments += other.assignments;
        higher += other.higher;
        ties += other.ties;
    }
};

struct Space {
    std::array<Draw, 4> groups;
    std::string slots;
    std::array<int, 128> group{};
    std::string input;

    Space(reuse::Messages const& pair, reuse::Key const& key, std::string_view condition)
        : input(pair.apply(key).x) {
        for (size_t i = 0; i < key.size(); ++i) {
            if (!key[i]) continue;
            int x = std::ranges::count(pair.x, char(i)), y = std::ranges::count(pair.y, char(i));
            if (!x && !y) continue;
            if (condition == "all") group[i] = 0;
            else if (condition == "six") {
                if (!x) continue;
            } else if (condition == "frequency") {
                if (!x) continue;
                group[i] = x - 1;
            } else if (condition == "shared") {
                if (!x) continue;
                group[i] = y != 0;
            } else if (condition == "both") {
                if (!x) continue;
                group[i] = 2 * (x - 1) + (y != 0);
            } else throw std::invalid_argument("Unknown condition");
            groups.at(group[i]).add(key[i]);
            if (x) slots += char(i);
        }
        if (slots.size() != 6) throw std::invalid_argument("Incorrect number of slots");
    }

    template<class Rank>
    Tally count(std::string const& signs, Rank const& score, int prefix) const {
        auto pool = groups;
        Tally result;
        auto masked = input;
        int cutoff = score(input);
        auto descend = [&](auto&& self, size_t pos, uint64_t weight) -> void {
            if (pos == slots.size()) {
                result.record(score(masked), cutoff, weight);
                return;
            }
            auto sign = static_cast<unsigned char>(slots[pos]);
            auto& counts = pool[group[sign]].counts;
            for (int j = 0; j < 26; ++j) {
                if (!counts[j] || (pos == 0 && j != prefix)) continue;
                for (size_t k = 0; k < signs.size(); ++k)
                    if (signs[k] == sign) masked[k] = 'A' + j;
                auto ways = counts[j]--;
                self(self, pos + 1, weight * ways);
                ++counts[j];
            }
        };
        descend(descend, 0, 1);
        return result;
    }
};
}
