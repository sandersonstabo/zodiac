#pragma once

#include "coordinate.hpp"

namespace emission::ordering {
struct Order {
    Shared slots;
    std::string name;

    explicit Order(Shared indices):slots(indices) {
        for (unsigned i:indices) name+=std::string_view("[AMEz").at(i);
    }

    Shared assign(Shared const& values) const {
        Shared key;
        for (unsigned j=0;j<5;++j) key[slots[j]]=values[j];
        return key;
    }
};

inline std::vector<Order> orders() {
    Shared indices{0,1,2,3,4};
    std::vector<Order> result;
    do result.emplace_back(indices); while (std::next_permutation(indices.begin(),indices.end()));
    return result;
}

inline std::vector<double> symmetrize(unsigned b,std::vector<double> const& prior) {
    if (b<5 || b>26 || prior.size()!=linkage::cells(b,5))
        throw std::invalid_argument("Invalid common-letter table");
    std::vector<double> averaged(prior.size());
    for (unsigned a=0;a<b;++a) for (unsigned c=a+1;c<b;++c) for (unsigned d=c+1;d<b;++d)
        for (unsigned e=d+1;e<b;++e) for (unsigned f=e+1;f<b;++f) {
            Shared orbit{a,c,d,e,f};
            double mass=0;
            do mass+=prior[number(b,orbit)]; while (std::next_permutation(orbit.begin(),orbit.end()));
            do averaged[number(b,orbit)]=mass/120; while (std::next_permutation(orbit.begin(),orbit.end()));
        }
    return averaged;
}

inline double slice(LetterTensor const& t,Shared const& x,Availability available,unsigned n,unsigned begin,unsigned end) {
    auto [h,a,m,e,z]=x;
    auto b=t.base,d=LetterTensor::stride;
    for (auto letter:x) available[letter]=0;
    if (!available[n]) return 0;
    double total=0;
    for (unsigned o=begin;o<end;++o) {
        if (!available[o] || o==n) continue;
        double u=t.opening[radix(b,e,z,a,o)*d+n]*t.ending[radix(b,m,h,a,o)*d+n];
        auto left=t.bridge.data()+radix(b,e,z,o,n)*d;
        auto right=t.center.data()+radix(b,z,m,h,o)*d;
        double dot=0;
        #pragma omp simd reduction(+:dot)
        for (unsigned k=0;k<d;++k) dot+=available[k]*left[k]*right[k];
        total+=u*dot*available[o];
    }
    return total*available[n];
}

inline double prefix(LetterTensor const& t,Shared const& x,Availability const& weights,Shared const& word) {
    if (x[1]!=word[0] || x[3]!=word[1] || x[4]!=word[3]) return 0;
    return slice(t,x,weights,word[2],word[4],word[4]+1);
}

constexpr unsigned letter(char a) { return a-'A'; }

constexpr std::array<Shared,3> phrases{{
    {letter('O'),letter('F'),letter('T'),letter('H'),letter('E')},
    {letter('O'),letter('N'),letter('T'),letter('H'),letter('E')},
    {letter('I'),letter('N'),letter('T'),letter('H'),letter('E')}
}};

inline Shared window(State const& s,Observation const& data) {
    Shared word;
    for (unsigned i=0;i<5;++i) word[i]=s.key[data.path.at(25+i).id]/width;
    return word;
}

struct Features {
    double fh{},fth{};
    std::array<double,3> phrase{};

    void add(Shared const& y,double p) {
        if (y[1]==letter('F') && y[3]==letter('H')) {
            fh+=p;
            if (y[2]==letter('T')) fth+=p;
        }
        for (unsigned i=0;i<3;++i) if (y==phrases[i]) phrase[i]+=p;
    }
};

struct Result {
    double positive{},total{},fh{},fth{},xWithFth{},xWithFthe{};
    Features y;
    std::array<double,3> xs{},paired{};

    void add(LetterTensor const& t,Shared const& key,Availability const& a,Shared const& word,
             double prior,double scale) {
        double amount=t.integrate(key,a);
        if (!(amount>=0 && amount<=prior*1.0000000001)) throw std::runtime_error("Invalid completion weight");
        positive+=prior*scale;
        total+=amount*scale;
        y.add(word,amount*scale);
        if (key[3]==letter('F') && key[4]==letter('H')) {
            fh+=amount*scale;
            fth+=slice(t,key,a,letter('T'),0,t.base)*scale;
        }
        for (unsigned i=0;i<3;++i) {
            auto p=prefix(t,key,a,phrases[i])*scale;
            xs[i]+=p;
            if (phrases[i]==word) paired[i]+=p;
            if (i==0 && word[1]==letter('F') && word[2]==letter('T') && word[3]==letter('H')) {
                xWithFth+=p;
                if (word[4]==letter('E')) xWithFthe+=p;
            }
        }
    }
};
}
