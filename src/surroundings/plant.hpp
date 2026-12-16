#pragma once

#include "segments.hpp"

namespace surroundings {
class Random {
    std::mt19937_64 engine;

public:
    explicit Random(uint64_t seed): engine(seed) {}

    uint64_t index(uint64_t n) {
        if (!n) throw std::invalid_argument("Empty choices");
        auto cut=(-n)%n;
        uint64_t x;
        do x=engine(); while (x<cut);
        return x%n;
    }
};

using Bijection=std::array<Bits,26>;
using Permutation=std::array<Bijection,19>;

inline Bijection shuffle(Random& random) {
    Bijection row{};
    for (unsigned i=0;i<26;++i) {
        row[i]=Bits{1}<<i;
        std::swap(row[i],row[random.index(i+1)]);
    }
    return row;
}

inline Permutation translate(Random& random) {
    Permutation result;
    for (auto& row:result) row=shuffle(random);
    return result;
}

inline Permutation conditioned(Random& random,Cells const& point,Cells const& to) {
    auto result=translate(random);
    for (size_t i=0;i<19;++i) {
        if (!std::has_single_bit(point[i]) || !std::has_single_bit(to[i]))
            throw std::invalid_argument("Expected a single output");
        auto& p=result[i];
        std::swap(p[std::countr_zero(point[i])],*std::find(p.begin(),p.end(),to[i]));
    }
    return result;
}

inline Cells transform(Cells const& box,Permutation const& key) {
    Cells result{};
    for (size_t i=0;i<19;++i)
        each(box[i],[&](unsigned b) {result[i]|=key[i][b];});
    return result;
}

inline Cells element(Cells const& box,Size rank) {
    Cells result{};
    for (size_t i=0;i<19;++i) {
        Bits mask=box[i];
        auto width=std::popcount(mask);
        unsigned n=rank%width;
        rank/=width;
        while (n--) mask&=mask-1;
        result[i]=mask&-mask;
    }
    if (rank) throw std::out_of_range("No such text");
    return result;
}

struct Template {
    Layout plan;
    std::vector<Cells> boxes;
    std::vector<uint64_t> cumulative;
    uint64_t volume{};

    static Layout base(unsigned r) {
        auto x=read_pattern("z13").symbols;
        Key k{};
        if (!assign(k,x,"IAMNOTONOYMIN")) throw std::logic_error("Inconsistent key");
        return Layout(x,read_pattern("z32").symbols,r,9,k);
    }

    explicit Template(unsigned r) : plan(base(r)) {
        Partition(plan,4).enumerate([&](Cells const& c) {
            auto v=size(c);
            if (!v || v+volume>UINT64_MAX) throw std::length_error("Unsupported population");
            volume+=v;
            boxes.push_back(c);
            cumulative.push_back(volume);
        });
    }

    Cells at(uint64_t rank) const {
        auto n=std::upper_bound(cumulative.begin(),cumulative.end(),rank)-cumulative.begin();
        return element(boxes.at(n),rank-(n?cumulative[n-1]:0));
    }

    Window emit(Batch& output,Permutation const& m) const {
        auto v=output.collect(plan,[&](auto const& put) {
            for (auto const& b:boxes) put(transform(b,m));
        });
        if (v.volume!=volume) throw std::logic_error("Alphabet changed a volume");
        return v;
    }
};

inline Cells from(std::string_view text) {
    if (text.size()!=19 || !std::ranges::all_of(text,uppercase))
        throw std::invalid_argument("Not a control string");
    Cells c{};
    for (size_t j=0;j<c.size();++j) c[j]=letter(text[j]);
    return c;
}
}
