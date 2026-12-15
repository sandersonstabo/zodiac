#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

namespace misprints {

using Positions = uint64_t;
constexpr Positions bit(unsigned i) { return Positions{1} << i; }

struct Matching {
    using Values = std::array<int,65>;
    using Weights = std::array<std::array<unsigned char,65>,65>;
    Weights weight{};

    Values maximize(int rows, int columns) const {
        Values u{}, v{}, found{}, from{};
        for (int i = 1; i <= rows; ++i) {
            found[0] = i;
            Values gap;
            std::fill_n(gap.begin(), columns+1, 10000);
            std::array<bool,65> seen{};
            int current = 0;
            do {
                seen[current] = true;
                int row = found[current], next = 0, delta = 10000;
                for (int j = 1; j <= columns; ++j) {
                    if (seen[j]) continue;
                    auto cost = -int(weight[row][j]) - u[row] - v[j];
                    if (cost < gap[j]) {
                        gap[j] = cost;
                        from[j] = current;
                    }
                    if (gap[j] < delta) {
                        delta = gap[j];
                        next = j;
                    }
                }
                for (int j = 0; j <= columns; ++j) {
                    if (seen[j]) {
                        u[found[j]] += delta;
                        v[j] -= delta;
                    } else gap[j] -= delta;
                }
                current = next;
            } while (found[current]);
            do {
                int last = from[current];
                found[current] = found[last];
                current = last;
            } while (current);
        }
        return found;
    }
};

struct Cycle {
    Positions kept{};
    int period{1}, phase{};

    int slot(int occurrence, bool second) const {
        return (occurrence + (second ? phase : 0)) % period;
    }
};

struct Letter {
    Positions sites{};
    std::array<unsigned char,64> ordinal{};
    unsigned left{}, right{};

    void add(unsigned i, bool second) {
        sites |= bit(i);
        ordinal[i] = static_cast<unsigned char>(second ? right++ : left++);
    }

    Cycle best(std::string_view signs, unsigned split, Positions active) const {
        Positions allowed = sites & active;
        if (!allowed) return {};
        std::array<int,128> signs_to_rows{};
        std::array<int,64> ids{};
        int unique = 0;
        for (auto t = allowed; t; t &= t-1) {
            int i = std::countr_zero(t);
            int& row = signs_to_rows[static_cast<unsigned char>(signs[i])];
            if (!row) row = ++unique;
            ids[i] = row;
        }
        Cycle winner;
        int limit = std::popcount(sites);
        int target = std::popcount(allowed);
        int score = -1;
        for (int step = 0; step < limit; ++step) {
            int period = 1 + (unique-1+step)%limit;
            int phases = left && right ? period : 1;
            for (int shift = 0; shift < phases; ++shift) {
                Cycle trial{0,period,shift};
                Matching graph;
                std::array<int,64> slots{};
                for (auto t = allowed; t; t &= t-1) {
                    auto i = static_cast<unsigned>(std::countr_zero(t));
                    int slot = 1 + trial.slot(ordinal[i], i >= split);
                    slots[i] = slot;
                    if (unique <= period) ++graph.weight[ids[i]][slot];
                    else ++graph.weight[slot][ids[i]];
                }
                auto found = graph.maximize(std::min(period,unique),std::max(period,unique));
                for (auto t = allowed; t; t &= t-1) {
                    int i = std::countr_zero(t);
                    bool keep = unique <= period ? found[slots[i]] == ids[i] : found[ids[i]] == slots[i];
                    if (keep) trial.kept |= bit(i);
                }
                int value = std::popcount(trial.kept);
                if (value == target) return trial;
                if (value > score) {
                    score = value;
                    winner = trial;
                }
            }
        }
        return winner;
    }
};

struct Fit {
    std::array<Cycle,26> row{};
    Positions kept{};

    void set(unsigned id, Cycle value) {
        kept = (kept & ~row[id].kept) | value.kept;
        row[id] = value;
    }
};

struct Conflict {
    Positions first{}, second{};
};

class Full {
    std::string signs, text;
    std::array<Letter,26> letters{};
    std::array<Positions,128> groups{};
    Positions all{};
    unsigned split;

    Conflict collision(Positions kept) const {
        Positions todo = kept;
        while (todo) {
            unsigned i = std::countr_zero(todo);
            auto one_sign = groups[static_cast<unsigned char>(signs[i])];
            auto first = letters[text[i]-'A'].sites;
            auto other = (one_sign & kept) & ~first;
            if (other) {
                auto second = letters[text[std::countr_zero(other)]-'A'].sites;
                return {one_sign & first,one_sign & second};
            }
            todo &= ~one_sign;
        }
        return {};
    }

    void descend(Positions active, Fit const& partial, Fit& best) const {
        if (std::popcount(partial.kept) <= std::popcount(best.kept)) return;
        auto clash = collision(partial.kept);
        if (!clash.first) {
            best = partial;
            return;
        }
        if (std::popcount(clash.first) > std::popcount(clash.second))
            std::swap(clash.first,clash.second);
        for (Positions drop : {clash.first,clash.second}) {
            auto id = text[std::countr_zero(drop)]-'A';
            auto next = active & ~drop;
            if (std::popcount(next) <= std::popcount(best.kept)) continue;
            auto child = partial;
            child.set(id,letters[id].best(signs,split,next));
            descend(next,child,best);
            if (std::popcount(partial.kept) <= std::popcount(best.kept)) return;
        }
    }

public:
    Full(std::string_view x, std::string_view y, std::string_view first, std::string_view second)
        : signs(std::string(x)+std::string(y)), text(std::string(first)+std::string(second)), split(x.size()) {
        if (x.size() != first.size() || y.size() != second.size() || signs.empty() || signs.size() > 64)
            throw std::invalid_argument("Misaligned or oversized text");
        for (unsigned i = 0; i < signs.size(); ++i) {
            auto s = static_cast<unsigned char>(signs[i]);
            if (s < '!' || s > '~' || text[i] < 'A' || text[i] > 'Z')
                throw std::invalid_argument("Expected complete uppercase text and ASCII signs");
            letters[text[i]-'A'].add(i,i>=split);
            groups[s] |= bit(i);
            all |= bit(i);
        }
    }

    int direct() const {
        int cost = 0;
        for (auto occurrences : groups) {
            if (!occurrences) continue;
            int best = 0;
            for (auto const& l : letters) best = std::max(best,std::popcount(l.sites & occurrences));
            cost += std::popcount(occurrences)-best;
        }
        return cost;
    }

    Fit optimum() const {
        Fit initial, best;
        for (unsigned id = 0; id < letters.size(); ++id)
            initial.set(id,letters[id].best(signs,split,all));
        descend(all,initial,best);
        return best;
    }

    std::string witness(Fit const& fit) const {
        std::string result(signs.size(),'\0');
        unsigned unused = 128;
        for (unsigned id = 0; id < letters.size(); ++id) {
            auto const& c = fit.row[id];
            auto const& l = letters[id];
            std::array<char,64> assigned{};
            auto slot = [&](unsigned i) { return c.slot(l.ordinal[i],i>=split); };
            for (auto t = c.kept; t; t &= t-1) {
                unsigned i = std::countr_zero(t);
                assigned[slot(i)] = signs[i];
            }
            for (auto t = l.sites; t; t &= t-1) {
                unsigned i = std::countr_zero(t);
                auto& mark = assigned[slot(i)];
                if (!mark) mark = static_cast<char>(unused++);
                result[i] = mark;
            }
        }
        return result;
    }

    bool valid(Fit const& fit, std::string_view repaired) const {
        if (signs.size() != repaired.size()) return false;
        for (unsigned i = 0; i < signs.size(); ++i) {
            if (bool(fit.kept & bit(i)) != (signs[i] == repaired[i])) return false;
            auto id = text[i]-'A';
            auto slot = [&](unsigned j) { return fit.row[id].slot(letters[id].ordinal[j],j>=split); };
            for (unsigned j = 0; j < i; ++j) {
                bool same = text[i] == text[j] && slot(i) == slot(j);
                if (same != (repaired[i] == repaired[j])) return false;
            }
        }
        return true;
    }

    int minimum() const {
        auto fit = optimum();
        auto corrected = witness(fit);
        if (!valid(fit,corrected)) throw std::logic_error("Invalid correction witness");
        return std::popcount(all ^ fit.kept);
    }
};

}
