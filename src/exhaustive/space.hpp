#pragma once

#include "profile.hpp"

namespace exhaustive {
using Bits = uint32_t;
constexpr unsigned max_groups = 8;
constexpr Bits alphabet = (1u << 26) - 1;

struct Group {
    Bits sites, letters;
};

struct Plan {
    std::vector<Group> groups;
    Bits required{};

    uint64_t volume() const {
        std::array<uint64_t, 1u << max_groups> totals{};
        totals[0] = 1;
        unsigned size = 1u << groups.size();
        for (Bits letter = 1; letter <= alphabet; letter <<= 1) {
            Bits can = 0;
            for (size_t i = 0; i < groups.size(); ++i) {
                if (letter & groups[i].letters) can |= 1u << i;
            }
            if (!can && !(letter & required)) continue;
            for (Bits mask = size; mask--; ) {
                uint64_t n = totals[mask];
                if (!n) continue;
                if (letter & required) totals[mask] = 0;
                for (Bits v = can & ~mask; v; v &= v - 1) totals[mask | (v & -v)] += n;
            }
        }
        return totals[size-1];
    }

    void arrange() {
        Bits placed = (1u << width) - 1;
        for (auto g : groups) placed &= ~g.sites;
        auto gain = [&](Group const& g) {
            double coverage = 0;
            for (int i = 0; i < width; ++i) {
                Bits scope = (31u << i) >> 4;
                if (!(scope & g.sites)) continue;
                int holes = std::popcount(scope & ~(placed | g.sites));
                coverage += 16u >> holes;
            }
            return coverage / std::popcount(g.letters);
        };
        for (auto it = groups.begin(); it != groups.end(); ++it) {
            auto pick = std::max_element(it, groups.end(), [&](auto a, auto b) { return gain(a) < gain(b); });
            std::iter_swap(it,pick);
            placed |= it->sites;
        }
    }
};

enum class Rulebook { historical, rotation, substitution };

class Space {
    Rulebook rule;
    std::string input, second, unseen;
    std::array<std::string,26> fixed;
    std::array<Bits,1u << max_groups> letters{}, sites{};

    void record(std::string_view shown) {
        std::array<char,128> assigned{};
        for (int i = 0; i < width; ++i) {
            char value = shown[i];
            if (value != '.' && !uppercase(value)) throw std::invalid_argument("Invalid known letter");
            auto& given = assigned.at(static_cast<unsigned char>(input[i]));
            if (given && given != value) throw std::invalid_argument("Inconsistent revealed letters");
            if (!given) {
                given = value;
                if (value == '.') unseen += input[i];
                else fixed[value-'A'] += input[i];
            }
        }
        if (unseen.size() > max_groups) throw std::length_error("Too many hidden sign classes");
    }

    bool admissible(std::string const& signs, unsigned capacity) const {
        if (signs.empty() || rule == Rulebook::substitution) return true;
        if (rule == Rulebook::rotation) return rotations_fit(signs,input,second);
        if (signs.size() > capacity) return false;
        if (signs.size() < capacity) {
            for (char c : signs) if (std::ranges::count(input, c) > 1) return false;
        }
        return rotations_fit(signs,input,second);
    }

public:
    Sequence base{};
    uint64_t total{};
    std::vector<Plan> plans;

    Space(std::string_view cipher, std::string_view shown, Letters const& capacity, std::string_view other = "",
          Rulebook model = Rulebook::historical)
        : rule(model), input(cipher), second(other) {
        if (input.size() != width || shown.size() != width) throw std::invalid_argument("Invalid sample length");
        if (!second.empty() && shown.find_first_not_of('.') != std::string_view::npos)
            throw std::invalid_argument("The joint projection requires the full short assignment");
        record(shown);
        for (int i = 0; i < width; ++i) base[i] = shown[i] == '.' ? 26 : shown[i] - 'A';
        for (Bits mask = 0; mask < (1u << unseen.size()); ++mask) {
            auto signs = subset(unseen,mask);
            for (int i = 0; i < width; ++i) {
                if (signs.find(input[i]) != std::string::npos) sites[mask] |= 1u << i;
            }
            for (int c = 0; c < 26; ++c) {
                if (admissible(signs + fixed[c],capacity[c])) letters[mask] |= 1u << c;
            }
        }
        bool direct = rule == Rulebook::substitution;
        Partitions(unseen,direct ? "" : input,direct ? "" : second).each([&](auto const& blocks) {
            Plan plan;
            plan.required = alphabet & ~letters[0];
            for (auto g : blocks) {
                if (!letters[g]) return;
                plan.groups.push_back({sites[g],letters[g]});
            }
            auto n = plan.volume();
            if (!n) return;
            plan.arrange();
            total += n;
            plans.push_back(std::move(plan));
        });
    }

    bool contains(std::string_view text) const {
        if (text.size() != width || !std::ranges::all_of(text,uppercase)) return false;
        std::array<Bits,26> masks{};
        std::array<char,max_groups> assigned{};
        for (int i = 0; i < width; ++i) {
            auto pos = unseen.find(input[i]);
            auto c = text[i];
            if (pos == std::string::npos) {
                if (c != 'A'+base[i]) return false;
            } else {
                if (assigned[pos] && assigned[pos] != c) return false;
                assigned[pos] = c;
                masks[c-'A'] |= 1u << pos;
            }
        }
        for (int c = 0; c < 26; ++c)
            if (!(letters[masks[c]] & (1u << c))) return false;
        return true;
    }
};
}
