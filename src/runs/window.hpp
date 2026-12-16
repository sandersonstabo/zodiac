#pragma once

#include "spelling.hpp"

namespace runs::window {
using Mask = std::uint32_t;
using Slots = std::array<Mask, 8>;
using Flags = std::uint16_t;

inline constexpr View pattern = "ABCDEFEGEHCAG";
inline constexpr std::array<View, 11> ranges{
    "short", "five", "six", "five", "six", "five", "six", "five", "six", "five", "six"
};
inline constexpr std::array<View, 11> constraint{
    "free","fixed","fixed","forced","forced","padded","padded",
    "separate","separate","separate-padded","separate-padded"
};

inline Mask bit(char c) {
    return 1u << symbol(c);
}

inline constexpr std::array<View,9> restrictions{
    "free","distance","distance","both","both","distance-padded","distance-padded","both-padded","both-padded"
};

inline Flags unitFlags(Flags basic,Slots const& s) {
    auto [a,e,n,z,c,k,m,h]=s;
    if ((a|e|n|z|c|k|m|h)&(bit('C')|bit('H'))) return 0;
    unsigned mask=basic&0x66u;
    if (!((a|n|c)&bit('D'))) {
        mask|=(mask&0x22u)<<2;
        if (!(k&bit('D'))) mask|=(mask&0x44u)<<2;
    }
    return mask;
}

inline char letter(Mask b) {
    return char('A' + std::countr_zero(b));
}

inline Text reading(Slots const& key) {
    Text out(pattern);
    for (char& c : out) c = letter(key[c - 'A']);
    return out;
}

struct Inventory {
    Mask multiple{}, closed{}, lone{}, absent{};
    std::array<Mask,5> classes{};

    Inventory(Alphabet const& first, Alphabet const& second) {
        for (size_t i = 0; i < 26; ++i) {
            auto a = first[i], b = second[i];
            auto value = 1u << i;
            if (std::min(a,b) >= 2) multiple |= value;
            if (a == b && a > 1) closed |= value;
            if (a == 1 && b == 1) lone |= value;
            if (!a || !b) absent |= value;
        }
        classes = {closed, multiple & ~closed, lone, absent, ((1u << 26) - 1) & ~(multiple | lone | absent)};
        if (std::popcount(lone | absent) < 6 || std::popcount(closed) != 3 ||
            std::popcount(multiple) != 10 || std::popcount(lone) != 4)
            throw std::invalid_argument("Unrecognized inventory");
    }

    Flags allow(Slots const& v) const {
        auto [a,e,n,z,c,k,m,h] = v;
        if (!(a & multiple) || !(n & multiple) || !(c & multiple)) return 1;
        auto leading = a | n | c | k;
        auto middle = leading | e | z;
        auto used = middle | m | h;
        unsigned mask = 1u | (1u << 9);
        if (!(used & absent)) mask |= 1u << 7;
        if (a & closed) {
            auto vacant = lone & ~used;
            if (vacant || (closed & ~middle) || (absent & ~used)) mask |= 1u << 5;
            if (!(used & absent) && (vacant || (closed & ~middle))) {
                mask |= 1u << 1;
                if (std::has_single_bit(vacant | (closed & ~leading))) mask |= 1u << 3;
            }
        }
        if (k & multiple) mask |= (mask & ~1u) << 1;
        return Flags(mask);
    }
};

struct Map {
    std::array<Size,8> at{};
    Size distance;

    Map(View edited, Size d) : distance(d) {
        for (size_t i = 0; i < edited.size(); ++i) {
            auto index = symbol(edited[i]);
            if (index < 8) at[index] = Size(i+1);
        }
    }

    template <class F>
    void complete(Inventory const& inventory, View text, F const& accept) const {
        Slots slots{};
        std::array<Size,2> free{};
        size_t vacancies = 0;
        Mask taken = 0;
        for (Size i = 0; i < at.size(); ++i) {
            if (at[i]) {
                slots[i] = bit(text[at[i]-1]);
                taken |= slots[i];
            } else {
                if (vacancies == 2) throw std::logic_error("Rule exceeds edit radius");
                free[vacancies++] = i;
            }
        }
        if (vacancies == 0) return accept(slots);
        for (auto group : inventory.classes) {
            auto choices = group & ~taken;
            if (!choices) continue;
            auto x = choices & -choices;
            slots[free[0]] = x;
            if (vacancies == 1) {
                accept(slots);
                continue;
            }
            for (auto other : inventory.classes) {
                auto candidates = other & ~taken & ~x;
                if (!candidates) continue;
                slots[free[1]] = candidates & -candidates;
                accept(slots);
            }
        }
    }
};

class Search {
    static constexpr unsigned width = 20;
    std::vector<std::uint64_t> filter;
    std::unordered_map<std::uint64_t, std::vector<Map>> rules;
    Inventory counts;

    static unsigned bucket(std::uint64_t key) {
        return unsigned(((key ^ (key >> 29)) * 0x9e3779b97f4a7c15ULL) >> (64 - width));
    }
public:
    Search(Alphabet const& a, Alphabet const& b)
        : filter(1u << (width-6)), counts(a,b) {
        for (auto const& [edited, d] : sphere(Text(pattern),2)) {
            auto id = signature(edited);
            auto cell = bucket(id);
            filter[cell >> 6] |= std::uint64_t(1) << (cell & 63);
            rules[id].emplace_back(edited, d);
        }
        for (auto& [_,list] : rules) {
            std::sort(list.begin(),list.end(),[](auto const& a, auto const& b) {
                return a.distance == b.distance ? a.at < b.at : a.distance < b.distance;
            });
        }
    }

    bool possible(std::uint64_t key) const {
        auto cell = bucket(key);
        return (filter[cell >> 6] >> (cell & 63)) & 1;
    }

    template <class F>
    void find(std::uint64_t key, View text, F const& f) const {
        auto it = rules.find(key);
        if (it == rules.end()) return;
        Flags done = 0;
        for (auto const& rule : it->second) {
            rule.complete(counts, text, [&](Slots const& slots) {
                unsigned extra = counts.allow(slots) & ~done;
                if (!extra) return;
                done |= extra;
                auto word = reading(slots);
                while (extra) {
                    auto j = std::countr_zero(extra);
                    f(size_t(j),Hit{rule.distance,word});
                    extra &= extra-1;
                }
            });
            if (done == (1u << ranges.size()) - 1) break;
        }
    }
};
}
