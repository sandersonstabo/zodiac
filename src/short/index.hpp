#pragma once

#include "regions.hpp"
#include "../boxes/solver.hpp"

namespace shortwords {
using spacing::Weight;
using spacing::Part;
using spacing::Corpus;
using spacing::Index;
using spacing::Number;

struct Stats {
    Weight equal = 0, changed = 0, best = 0, other = 0;
    bool operator==(Stats const&) const = default;
};

struct Arrangement {
    static constexpr std::string_view original = "AENz0K0M0[NAM";
    std::string signs;
    std::array<unsigned,13> cells{};

    explicit Arrangement(std::string_view order = original) : signs(order) {
        if (!std::ranges::is_permutation(signs,original))
            throw std::invalid_argument("Expected the Z13 signs in a reading order");
        for (unsigned i = 0; i < cells.size(); ++i) cells[i] = original.find(signs[i]);
    }

    Mask apply(Mask const& source) const {
        Mask result;
        for (unsigned i = 0; i < cells.size(); ++i) result[i] = source[cells[i]];
        return result;
    }
};

struct Tile {
    Index const& forms;
    unsigned start, end;
    std::array<unsigned,4> stride{};
    unsigned dimensions = 1, variable = 0;
    std::array<unsigned,13> repeat{}, which{};
    unsigned fixed = 0;
    std::array<unsigned,4> flexible{}, position{};
    unsigned open = 0;
    std::vector<uint32_t> offsets, members;

    Tile(Index const& word, unsigned i, unsigned j, Arrangement const& order) :
        forms(word), start(i), end(j) {
        auto const& signs = order.signs;
        if (i>=j || j>13 || forms.size() >= spacing::absent/2) throw std::invalid_argument("Unexpected word span");
        for (unsigned u = i; u < j; ++u) {
            if (auto p = repeated.find(signs[u]); p != repeated.npos) {
                repeat[fixed] = p;
                which[fixed++] = u-i;
                if (!stride[p]) {
                    stride[p] = dimensions;
                    dimensions *= 26;
                }
            } else {
                unsigned w = single.find(signs[u]);
                variable |= 1u<<w;
                flexible[open] = w;
                position[open++] = u-i;
            }
        }
        offsets.resize(dimensions+1);
        project([&](unsigned key, uint32_t){
            if (offsets[key+1] == UINT32_MAX) throw std::overflow_error("Too many forms");
            ++offsets[key+1];
        });
        uint64_t sum = 0;
        for (auto& entry : offsets) {
            sum += entry;
            if (sum > UINT32_MAX) throw std::overflow_error("Too many forms");
            entry = uint32_t(sum);
        }
        members.resize(sum);
        auto cursor = offsets;
        project([&](unsigned key, uint32_t tag){ members[cursor[key]++] = tag; });
    }

    template<typename Emit>
    void project(Emit const& send) const {
        for (uint32_t id = 0; id < forms.size(); ++id) {
            auto const& x = forms[id].text;
            for (unsigned skip = 0; skip <= fixed; ++skip) {
                unsigned key = 0, seen = 0;
                std::array<char,4> assigned{};
                bool consistent = true;
                for (unsigned j = 0; j < fixed; ++j) {
                    if (j == skip) continue;
                    auto r = repeat[j];
                    auto letter = x[which[j]];
                    if (seen&(1u<<r)) {
                        if (assigned[r] != letter) {
                            consistent = false;
                            break;
                        }
                    } else {
                        assigned[r] = letter;
                        seen |= 1u<<r;
                        key += stride[r]*(letter-'A');
                    }
                }
                if (!consistent) continue;
                if (skip == fixed) {
                    send(key,2*id);
                    continue;
                }
                auto r = repeat[skip];
                auto c = x[which[skip]];
                if (seen & (1u<<r)) {
                    if (assigned[r] != c) send(key,2*id+1);
                } else {
                    for (char a = 'A'; a <= 'Z'; ++a)
                        if (a != c) send(key+stride[r]*(a-'A'),2*id+1);
                }
            }
        }
    }

    unsigned code(Values const& v) const {
        return stride[0]*v[0]+stride[1]*v[1]+stride[2]*v[2]+stride[3]*v[3];
    }

    Stats score(unsigned id, Domain const& row) const {
        Stats out;
        for (auto j = offsets[id]; j < offsets[id+1]; ++j) {
            auto tag = members[j];
            auto const& form = forms[tag/2];
            auto charge = tag&1u;
            bool accepted = true;
            for (unsigned p = 0; p < open; ++p) {
                auto letters = row[flexible[p]];
                if (letters & boxes::bit(form.text[position[p]])) continue;
                if (charge) {
                    accepted = false;
                    break;
                }
                charge = std::popcount(letters);
            }
            if (!accepted) continue;
            if (!charge) {
                out.equal += form.count;
                if (!out.best) out.best = form.count;
            } else {
                out.changed += form.count*charge;
                if (!out.other) out.other = form.count;
            }
        }
        return out;
    }
};

inline constexpr unsigned locations = 13*14/2;
inline constexpr unsigned slot(unsigned i, unsigned j) { return (j*(j-1))/2+i; }

struct Lexicon {
    std::vector<Tile> entries;
    std::array<size_t,locations> clipped{}, whole{};

    explicit Lexicon(Corpus const& corpus, Arrangement const& order = Arrangement{}) {
        entries.reserve(2*locations);
        for (unsigned j = 1; j <= 13; ++j) for (unsigned i = 0; i < j; ++i) {
            auto part = spacing::part(i,j,13);
            auto ix = slot(i,j);
            whole[ix] = entries.size();
            entries.emplace_back(corpus.index(Part::Word,j-i),i,j,order);
            if (part == Part::Word) {
                clipped[ix] = whole[ix];
                continue;
            }
            clipped[ix] = entries.size();
            entries.emplace_back(corpus.index(part,j-i),i,j,order);
        }
    }

    uint64_t bytes() const {
        uint64_t total = 0;
        for (auto const& t : entries) total += (t.members.size()+t.offsets.size())*4;
        return total;
    }
};
}
