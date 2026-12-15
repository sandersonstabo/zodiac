#pragma once

#include "coupling.hpp"

#include <bit>
#include <numeric>

namespace alignment {
using Locations = std::array<int, 5>;
enum class Keep { all, first, last, single };

inline bool retain(std::string_view text, size_t i, Keep rule) {
    if (rule == Keep::first) return text.find(text.at(i)) == i;
    if (rule == Keep::last) return text.rfind(text.at(i)) == i;
    if (rule == Keep::single) return std::ranges::count(text, text.at(i)) == 1;
    return true;
}

inline std::string project(std::string_view text, Keep rule) {
    std::string result;
    for (size_t i = 0; i < text.size(); ++i)
        if (retain(text, i, rule)) result += text[i];
    return result;
}

struct Template {
    std::string pattern;
    int delta;
    int offset;
    Keep layout;

    char read(int i) const {
        auto length = static_cast<int>(pattern.size());
        return pattern[(delta * i + offset + length) % length];
    }
};

struct Collection {
    std::vector<Template> forms;
    std::string y;
    std::string slots;
    std::array<std::array<int, 26>, 4> coordinate{};
    std::array<int, 26> raw{};

    Collection(std::string_view x, std::string const& long_text, int depth, bool broad) : y(long_text) {
        slots = project(y, Keep::single);
        if (slots.size() != 26) throw std::invalid_argument("Need 26 singletons");
        for (size_t i = 0; i < slots.size(); ++i) raw[i] = static_cast<int>(y.find(slots[i]));
        for (Keep layout : {Keep::single, Keep::all, Keep::first, Keep::last}) {
            if (!broad && layout != Keep::single) continue;
            auto reading = project(y, layout);
            for (size_t i = 0; i < slots.size(); ++i)
                coordinate[static_cast<int>(layout)][i] = static_cast<int>(reading.find(slots[i]));
            for (Keep keep : {Keep::all, Keep::first, Keep::last}) {
                if (!broad && keep != Keep::all) continue;
                auto pattern = project(x, keep);
                int n = static_cast<int>(pattern.size());
                for (int step = 1; step < n; ++step) {
                    if (std::gcd(n, step) != 1) continue;
                    if (step != 1 && (depth == 0 || (depth == 1 && step != n - 1))) continue;
                    for (int j = 0; j < n; ++j) forms.push_back({pattern, step, j, layout});
                }
            }
        }
    }

    int position(Template const& t, int slot) const {
        return coordinate[static_cast<int>(t.layout)].at(slot);
    }

    Locations observed() const {
        Locations result;
        for (size_t j = 0; j < result.size(); ++j) {
            auto index = slots.find(coupling::shared[j]);
            if (index == std::string::npos) throw std::invalid_argument("A shared sign is absent");
            result[j] = static_cast<int>(index);
        }
        return result;
    }
};

struct Match {
    bool four, tight, five;
    bool operator==(Match const&) const = default;
};

struct Tally {
    uint64_t size{}, four{}, tight{}, five{};
    void add(Match const& match) {
        ++size;
        four += match.four;
        tight += match.tight;
        five += match.five;
    }
    void join(Tally const& other) {
        size += other.size;
        four += other.four;
        tight += other.tight;
        five += other.five;
    }
};

template<size_t N>
struct Masks {
    struct Entry {
        std::array<uint64_t, N> exact{}, near{};
    };

    std::array<std::array<Entry, 26>, 5> masks{};

    explicit Masks(Collection const& input) {
        if (input.forms.size() > 64 * N) throw std::invalid_argument("Too many alignments");
        for (size_t j = 0; j < input.forms.size(); ++j) {
            auto const& t = input.forms[j];
            uint64_t bit = uint64_t{1} << (j % 64);
            for (size_t k = 0; k < 5; ++k) {
                for (int i = 0; i < 26; ++i) {
                    auto& m = masks[k][i];
                    int pos = input.position(t, i);
                    char label = coupling::shared[k];
                    if (t.read(pos) == label) m.exact[j / 64] |= bit;
                    if (t.read(pos + 1) == label || t.read(pos - 1) == label) m.near[j / 64] |= bit;
                }
            }
        }
    }

    Match assess(Locations const& p) const {
        auto& a = masks[0][p[0]];
        auto& b = masks[1][p[1]];
        auto& c = masks[2][p[2]];
        auto& d = masks[3][p[3]];
        auto& e = masks[4][p[4]];
        uint64_t four = 0, tight = 0, five = 0;
        for (size_t i = 0; i < N; ++i) {
            auto ab = a.exact[i] & b.exact[i], de = d.exact[i] & e.exact[i];
            auto abc = ab & c.exact[i], cde = c.exact[i] & de;
            auto drop_a = b.exact[i] & cde, drop_b = a.exact[i] & cde, drop_c = ab & de;
            auto drop_d = abc & e.exact[i], drop_e = abc & d.exact[i];
            four |= drop_a | drop_b | drop_c | drop_d | drop_e;
            tight |= (drop_a & a.near[i]) | (drop_b & b.near[i]) | (drop_c & c.near[i])
                     | (drop_d & d.near[i]) | (drop_e & e.near[i]);
            five |= abc & de;
        }
        return {four != 0, (tight | five) != 0, five != 0};
    }
};

inline constexpr std::array populations{
    "all", "classes", "fixed_marks", "five_slots", "gaps", "fixed_gaps", "gaps_span",
    "same_rows", "row_classes", "fixed_rows", "class_slots", "row_slots"
};
using Totals = std::array<Tally, populations.size()>;

struct Populations {
    std::array<int, 26> raw;
    std::array<bool, 26> capital{}, supplied{};
    Locations observed;
    std::array<std::vector<std::pair<int, int>>, 2> arcs;

    Populations(std::string_view x, Collection const& input) : raw(input.raw), observed(input.observed()) {
        for (int i = 0; i < 26; ++i) {
            char c = input.slots[i];
            capital[i] = c >= 'A' && c <= 'Z';
            supplied[i] = coupling::shared.find(c) != std::string_view::npos;
        }
        for (size_t gap = 1; gap <= 2; ++gap) {
            for (size_t i = gap; i < x.size(); ++i) {
                auto a = coupling::shared.find(x[i - gap]), b = coupling::shared.find(x[i]);
                if (a < 5 && b < 5 && a != b) arcs[gap - 1].emplace_back(a, b);
            }
        }
    }

    void record(Totals& out, Locations const& p, Match hit) const {
        bool capitals = true, slot = true, row = true;
        for (int i = 0; i < 5; ++i) {
            capitals &= capital[p[i]] == (i < 3);
            slot &= supplied[p[i]];
            row &= (raw[p[i]] < 17) == (raw[observed[i]] < 17);
        }
        bool fixed = capitals && p[3] == observed[3] && p[4] == observed[4];
        out[0].add(hit);
        if (capitals) out[1].add(hit);
        if (fixed) out[2].add(hit);
        if (slot) out[3].add(hit);
        if (row) out[7].add(hit);
        if (capitals && row) out[8].add(hit);
        if (fixed && row) out[9].add(hit);
        if (slot && capitals) out[10].add(hit);
        if (slot && row) out[11].add(hit);
        for (int gap = 1; gap <= 2; ++gap) {
            bool good = false;
            for (auto [a, b] : arcs[gap - 1]) good |= raw[p[b]] - raw[p[a]] == gap;
            if (!good) return;
        }
        out[4].add(hit);
        if (fixed) out[5].add(hit);
        int lo = 17, hi = 0;
        for (int i : p) {
            lo = std::min(lo, raw[i] % 17);
            hi = std::max(hi, raw[i] % 17);
        }
        if (hi - lo <= 4) out[6].add(hit);
    }
};

template<size_t N>
Totals count(std::string_view x, Collection const& input) {
    Populations groups(x, input);
    Masks<N> scorer(input);
    std::array<Totals, 26> parts{};
    #pragma omp parallel for schedule(static)
    for (int a = 0; a < 26; ++a) {
        Locations p{a};
        auto assign = [&](auto&& self, int k, uint32_t rest) -> void {
            if (k == 5) {
                groups.record(parts[a], p, scorer.assess(p));
                return;
            }
            for (auto free = rest; free; free &= free - 1) {
                p[k] = std::countr_zero(free);
                self(self, k + 1, rest ^ (1U << p[k]));
            }
        };
        assign(assign, 1, ((1U << 26) - 1) ^ (1U << a));
    }
    Totals result{};
    for (auto const& partial : parts)
        for (size_t k = 0; k < result.size(); ++k) result[k].join(partial[k]);
    return result;
}
}
