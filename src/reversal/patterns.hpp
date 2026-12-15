#pragma once
#include "../pattern.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <memory>
#if defined(__BMI2__)
#include <immintrin.h>
#endif

namespace reversal {
constexpr unsigned extent = 13;
constexpr unsigned pairs = 78;
constexpr unsigned patterns = 900900;
constexpr unsigned selections = 1u << extent;

struct Shape {
    unsigned triple{};
    std::array<unsigned,3> pair{};

    explicit Shape(std::string_view symbols) {
        if (symbols.size() != extent) throw std::invalid_argument("Expected thirteen signs");
        std::array<unsigned,256> masks{};
        for (unsigned i = 0; i < extent; ++i) masks[static_cast<unsigned char>(symbols[i])] |= 1u << i;
        unsigned p = 0;
        for (auto mask : masks) {
            switch (std::popcount(mask)) {
                case 0: case 1: break;
                case 2: pair.at(p++) = mask; break;
                case 3:
                    if (triple) throw std::invalid_argument("Multiple triples");
                    triple = mask;
                    break;
                default: throw std::invalid_argument("Expected at most three equal signs");
            }
        }
        if (p != 3 || !triple) throw std::invalid_argument("Unexpected multiplicities");
        std::ranges::sort(pair);
    }
};

struct PatternMap {
    std::array<unsigned char,selections> small{};
    std::vector<unsigned> prefix;
    std::array<unsigned char,128> ends{};

    PatternMap() : prefix(pairs*pairs*pairs) {
        std::vector<unsigned> blocks;
        unsigned endings = 0;
        for (unsigned i = 0; i < selections; ++i) {
            if (i < ends.size() && std::popcount(i) == 3) ends[i] = endings++;
            if (std::popcount(i) != 2) continue;
            small[i] = blocks.size();
            blocks.push_back(i);
        }
        unsigned next = 0;
        for (auto a : blocks) for (auto b : blocks) if (a < b && !(a & b))
            for (auto c : blocks) if (b < c && !((a|b) & c)) {
                prefix[slot(a,b,c)] = next;
                next += endings;
            }
        if (next != patterns || blocks.size() != pairs || endings != 35)
            throw std::logic_error("Incorrect pattern count");
    }

    unsigned slot(unsigned a, unsigned b, unsigned c) const {
        return (small[a]*pairs+small[b])*pairs+small[c];
    }

    static unsigned compress(unsigned t, unsigned omitted) {
#if defined(__BMI2__)
        return _pext_u32(t,~omitted);
#else
        unsigned result = 0;
        for (; t; t &= t-1) {
            unsigned i = std::countr_zero(t);
            result |= 1u << (i-std::popcount(omitted & ((1u<<i)-1)));
        }
        return result;
#endif
    }

    unsigned index(unsigned a, unsigned b, unsigned c, unsigned t) const {
        return prefix[slot(a,b,c)] + ends[compress(t,a|b|c)];
    }

    unsigned index(Shape const& s) const {
        return index(s.pair[0],s.pair[1],s.pair[2],s.triple);
    }
};

struct Coincidences {
    std::array<unsigned,pairs> edges;
    std::array<unsigned,286> triples;
    unsigned ne = 0, nt = 0;
    explicit Coincidences(std::string_view text) {
        unsigned seen[26]{};
        for (unsigned i = 0; i < extent; ++i) {
            unsigned& group = seen[text[i]-'A'];
            for (unsigned rest = group; rest; rest &= rest-1) {
                unsigned edge = (1u<<i) | (rest & -rest);
                edges[ne++] = edge;
                for (unsigned left = rest & (rest-1); left; left &= left-1)
                    triples[nt++] = edge | (left & -left);
            }
            group |= 1u << i;
        }
    }

    template<class Pair, class Full>
    void enumerate(PatternMap const& map, bool exact, Pair partial, Full match) const {
        for (unsigned i = 0; i < ne; ++i) for (unsigned j = i+1; j < ne; ++j) {
            unsigned ab = edges[i] | edges[j];
            if (edges[i] & edges[j]) continue;
            partial(map.small[edges[i]],map.small[edges[j]]);
            if (!exact) continue;
            for (unsigned k = j+1; k < ne; ++k) {
                if (ab & edges[k]) continue;
                unsigned abc = ab | edges[k];
                for (unsigned l = 0; l < nt; ++l) {
                    if (!(abc & triples[l])) match(map.index(edges[i],edges[j],edges[k],triples[l]));
                }
            }
        }
    }
};

enum class Feasibility { too_far, one, exact };

inline Feasibility feasibility(std::string_view word) {
    unsigned n[26]{};
    for (char a : word) ++n[a-'A'];
    unsigned available = 0, taken = 20;
    for (unsigned v : n) {
        available += v/2;
        if (v >= 3) taken = std::min(taken,v/2-(v-3)/2);
    }
    if (available >= taken+3) return Feasibility::exact;
    if (available >= 4 || available >= taken+2) return Feasibility::one;
    return Feasibility::too_far;
}
}
