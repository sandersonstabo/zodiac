#pragma once

#include "../rotation.hpp"

#include <array>

namespace edits {

using Bits = uint64_t;
using Groups = std::array<Bits, 26>;

constexpr Bits single(unsigned i) { return Bits{1} << i; }

inline Groups read(std::string_view text, unsigned start = 0) {
    if (start > 64 || text.size() > 64 - start) throw std::invalid_argument("Too many positions");
    Groups letters{};
    for (unsigned i = 0; i < text.size(); ++i) {
        if (text[i] == '.') continue;
        if (!uppercase(text[i])) throw std::invalid_argument("Invalid reading");
        letters[text[i] - 'A'] |= single(i + start);
    }
    return letters;
}

inline Groups combine(Groups left, Groups const& right) {
    for (int i = 0; i < 26; ++i) left[i] |= right[i];
    return left;
}

struct Collision {
    std::array<Bits, 3> choices{};
};

struct Attempt {
    int changes;
    Bits discarded{};
};

class Model {
    std::string x, y, text;
    std::array<Bits, 128> positions{};
    std::array<Bits, 64> equal{}, incompatible{};
    std::array<std::vector<std::pair<Bits, Bits>>, 64> triples;
    Bits recorded{}, repeated{}, singles{};

    Bits block(Bits positions_in_letter) const {
        return positions_in_letter & equal[std::countr_zero(positions_in_letter)];
    }

    Collision conflict(Groups const& obs, Bits active) const {
        for (auto raw : obs) {
            Bits letter = raw & active;
            for (Bits todo = letter; todo; todo &= todo - 1) {
                int first = std::countr_zero(todo);
                Bits other = equal[first] & active & ~letter;
                if (other) return {{letter & equal[first], block(other & label_of(obs, other))}};
                Bits rival = incompatible[first] & letter;
                if (rival) return {{letter & equal[first], block(rival)}};
                if (std::popcount(letter) >= 3) {
                    for (auto [a, b] : triples[first]) {
                        if ((a & letter) && (b & letter))
                            return {{letter & equal[first], letter & a, letter & b}};
                    }
                }
            }
        }
        return {};
    }

    static Bits label_of(Groups const& obs, Bits any) {
        Bits bit = any & -any;
        for (Bits row : obs) if (bit & row) return row;
        throw std::logic_error("Unlabeled position");
    }

    std::string signs(Bits m) const {
        std::string group;
        while (m) {
            auto i = std::countr_zero(m);
            group += text[i];
            m &= ~equal[i];
        }
        return group;
    }

    bool literal(Bits m) const {
        return rotations_fit(signs(m), x, y);
    }

    bool fill(Groups& sets, Bits missing) const {
        if (!missing) return true;
        Bits group = equal[std::countr_zero(missing)];
        bool fresh = false;
        for (Bits& assigned : sets) {
            if (!assigned && fresh) continue;
            fresh |= !assigned;
            Bits before = assigned;
            assigned |= group;
            if (literal(assigned) && fill(sets, missing & ~group)) return true;
            assigned = before;
        }
        return false;
    }

    Attempt search(Groups const& obs, Bits active, int limit, Bits locked) const {
        auto edge = conflict(obs, active);
        Attempt best{limit + 1};
        if (edge.choices[0]) {
            if (limit == 0) return best;
            for (Bits choice : edge.choices) {
                int spend = std::popcount(choice);
                if (!choice || (locked & choice) || spend >= best.changes) continue;
                Attempt below = search(obs, active & ~choice, best.changes - 1 - spend, locked);
                if (below.changes + spend < best.changes)
                    best = {below.changes + spend, below.discarded | choice};
                if (best.changes == 1) break;
            }
            return best;
        }
        Groups assigned{};
        Bits missing = recorded;
        int used = 0;
        Bits failed = 0;
        for (unsigned i = 0; i < 26; ++i) {
            auto marks = obs[i] & active;
            if (!marks) continue;
            ++used;
            assigned[i] = marks;
            for (Bits pending = marks; pending; pending &= pending - 1)
                missing &= ~equal[std::countr_zero(pending)];
            if (std::popcount(marks) >= 3 && !literal(marks)) {
                failed = marks;
                break;
            }
        }
        auto freely_filled = [&] {
            if (!missing) return true;
            if (used + std::popcount(missing & repeated) + bool(missing & singles) <= 26) return true;
            return fill(assigned, missing);
        };
        if (!failed && freely_filled()) return {0, 0};
        if (limit == 0) return best;
        for (Bits candidate = failed ? failed : active; candidate;) {
            Bits choice = block(candidate);
            candidate &= ~choice;
            int spend = std::popcount(choice);
            if ((locked & choice) || spend >= best.changes) continue;
            Attempt below = search(obs, active & ~choice, best.changes - spend - 1, locked);
            if (below.changes + spend < best.changes)
                best = {below.changes + spend, below.discarded | choice};
            if (best.changes == 1) break;
        }
        return best;
    }

public:
    Model(std::string first, std::string second) : x(std::move(first)), y(std::move(second)), text(x + y) {
        if (text.empty() || text.size() > 64 || !std::ranges::all_of(text, [](unsigned char c) {
                return c >= '!' && c <= '~';
            })) throw std::invalid_argument("Invalid ciphertext");
        for (unsigned i = 0; i < text.size(); ++i) positions[text[i]] |= single(i);
        for (unsigned i = 0; i < text.size(); ++i) {
            recorded |= single(i);
            equal[i] = positions[text[i]];
            if (std::popcount(equal[i]) == 1) singles |= single(i);
            else if (int(i) == std::countr_zero(equal[i])) repeated |= single(i);
        }
        Constraints rules(x, y);
        for (auto const& edge : rules.conflicts) {
            Bits a = positions[edge[0]], b = positions[edge[1]];
            for (Bits left = a; left; left &= left - 1) {
                auto i = std::countr_zero(left);
                if (edge.size() == 2) incompatible[i] |= b;
                else triples[i].emplace_back(b, positions[edge[2]]);
            }
        }
    }

    Attempt minimum(Groups const& obs, int limit, Bits locked = 0) const {
        if (limit < 0 || limit > 64) throw std::invalid_argument("Invalid limit");
        Bits active = 0;
        for (Bits row : obs) {
            if (row & (~recorded | active)) throw std::invalid_argument("Overlapping or excess positions");
            active |= row;
        }
        return search(obs, active, limit, locked);
    }

    std::string witness(Groups const& obs, Attempt a) const {
        Groups labels{};
        Bits missing = recorded;
        for (int i = 0; i < 26; ++i) {
            for (Bits marks = obs[i] & ~a.discarded; marks; marks &= marks - 1) {
                auto all = equal[std::countr_zero(marks)];
                if ((recorded & ~missing & ~labels[i]) & all) throw std::logic_error("Inconsistent key");
                labels[i] |= all;
                missing &= ~all;
            }
            if (!literal(labels[i])) throw std::logic_error("Invalid rotation");
        }
        if (!fill(labels, missing)) throw std::logic_error("Missing completion");
        std::string out(text.size(), '.');
        int actual = 0;
        for (unsigned i = 0; i < 26; ++i) {
            actual += std::popcount(obs[i] & ~labels[i]);
            for (Bits pos = labels[i]; pos; pos &= pos - 1)
                out[std::countr_zero(pos)] = static_cast<char>('A' + i);
        }
        if (actual != a.changes) throw std::logic_error("Wrong cost");
        return out;
    }
};

}
