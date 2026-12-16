#pragma once

#include "layout.hpp"
#include "../reversal/patterns.hpp"
#include <numeric>

namespace intervals {
using Frequency = std::vector<uint32_t>;

struct Matrix {
    static constexpr unsigned capacity = 180180;
    static constexpr unsigned marked = reversal::patterns/35*21;
    reversal::PatternMap map;
    std::array<uint8_t,512> tail{};
    std::array<uint32_t,reversal::pairs*reversal::pairs> entry{};

    Matrix() {
        unsigned total = 0, next = 0;
        for (unsigned a = 0; a<tail.size(); ++a) if (std::popcount(a)==3) tail[a]=next++;
        for (unsigned a = 1; a<reversal::selections; ++a) if (std::popcount(a)==2)
            for (unsigned b = a+1; b<reversal::selections; ++b) if (std::popcount(b)==2 && !(a&b)) {
                entry[slot(a,b)] = total;
                total += next;
            }
        if (total!=capacity || next!=84) throw std::logic_error("Incorrect change-of-pair table");
    }

    unsigned slot(Bits a, Bits b) const {
        return map.small[a]*reversal::pairs + map.small[b];
    }

    unsigned withoutPair(Bits a, Bits b, Bits t) const {
        return entry[slot(a,b)]+tail[map.compress(t,a|b)];
    }

    unsigned four(Bits a, Bits b, Bits c, Bits d) const {
        return map.prefix[map.slot(a,b,c)]/35*21+map.small[map.compress(d,a|b|c)];
    }
};

struct Scores {
    uint64_t exact{}, close{};
    Scores& operator+=(Scores other) {
        exact += other.exact;
        close += other.close;
        return *this;
    }
};

struct Marginal {
    Frequency full = Frequency(reversal::patterns);
    Frequency broken = Frequency(Matrix::capacity);
    Frequency reduced = Frequency(Matrix::marked);
    uint64_t windows = 0;

    void observe(Matrix const& matrix, std::string_view text) {
        ++windows;
        reversal::Coincidences links(text);
        auto const& e = links.edges;
        for (unsigned i = 0; i<links.ne; ++i) for (unsigned j = i+1; j<links.ne; ++j) {
            Bits a = e[i], b = e[j];
            if (a&b) continue;
            for (unsigned q = 0; q<links.nt; ++q) if (!((a|b)&links.triples[q]))
                ++broken[matrix.withoutPair(a,b,links.triples[q])];
            for (unsigned k = j+1; k<links.ne; ++k) {
                Bits c = e[k], used = a|b|c;
                if ((a|b)&c) continue;
                for (unsigned q = 0; q<links.nt; ++q) if (!(used&links.triples[q]))
                    ++full[matrix.map.index(a,b,c,links.triples[q])];
                for (unsigned l = k+1; l<links.ne; ++l) if (!(used&e[l]))
                    ++reduced[matrix.four(a,b,c,e[l])];
            }
        }
    }

    Scores scores(Matrix const& matrix, Layout item) const {
        auto& p = item.pairs;
        std::ranges::sort(p);
        auto [a,b,c] = p;
        Bits t = item.triple;
        uint64_t exact = full[matrix.map.index(a,b,c,t)];
        uint64_t sum = broken[matrix.withoutPair(a,b,t)];
        sum += broken[matrix.withoutPair(a,c,t)];
        sum += broken[matrix.withoutPair(b,c,t)];
        for (Bits r = t; r; r &= r-1) {
            Bits d = t^(r&-r);
            unsigned index;
            if (d<a) index = matrix.four(d,a,b,c);
            else if (d<b) index = matrix.four(a,d,b,c);
            else if (d<c) index = matrix.four(a,b,d,c);
            else index = matrix.four(a,b,c,d);
            sum += reduced[index];
        }
        if (sum<6*exact || sum>5*exact+windows) throw std::logic_error("Inconsistent one-error counts");
        return {exact,sum-5*exact};
    }

    void add(Marginal const& other) {
        auto merge = [](Frequency& left, Frequency const& right) {
            std::transform(left.begin(),left.end(),right.begin(),left.begin(),std::plus<>{});
        };
        merge(full,other.full);
        merge(broken,other.broken);
        merge(reduced,other.reduced);
        windows += other.windows;
    }
};
}
