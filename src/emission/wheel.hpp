#pragma once

#include "../reading.hpp"
#include <array>
#include <cstdint>
#include <cmath>
#include <limits>

namespace emission {
constexpr unsigned limit=7;
using Slots=std::array<uint8_t,limit>;
using Counts=std::array<unsigned,26>;

inline Counts inventory(std::string const& code) {
    Solution key(code);
    Counts result{};
    for (unsigned i=0;i<26;++i) {
        result[i]=std::max(1,key.capacity[i]);
        if (result[i]>limit) throw std::invalid_argument("Oversized wheel");
    }
    return result;
}

inline std::vector<Slots> rotations(unsigned m) {
    if (m==0 || m>limit) throw std::invalid_argument("Invalid wheel length");
    std::vector<Slots> ring;
    std::array<unsigned,limit> order{};
    std::iota(order.begin(),order.end(),0);
    do {
        Slots next{};
        for (unsigned j=0;j<m;++j) next[order[j]]=order[(j+1)%m];
        ring.push_back(next);
    } while (std::next_permutation(order.begin()+1,order.begin()+m));
    return ring;
}

inline unsigned factorial(unsigned n) {
    unsigned product=1;
    for (unsigned j=2;j<=n;++j) product*=j;
    return product;
}

struct History {
    std::string names;
    unsigned starts{},edges{};
    std::array<std::array<unsigned,limit>,limit> steps{};

    void add(std::string_view symbols) {
        if (symbols.empty()) return;
        ++starts;
        int prev=-1;
        for (auto c:symbols) {
            auto ix=names.find(c);
            if (ix==names.npos) {
                ix=names.size();
                names.push_back(c);
            }
            if (ix>=limit) throw std::invalid_argument("Too many symbols in one history");
            if (prev!=-1) {
                ++edges;
                ++steps[prev][ix];
            }
            prev=int(ix);
        }
    }
};

struct Profile {
    unsigned capacity,observed,starts,length;
    std::vector<unsigned> hits;

    Profile(unsigned m,History const& h)
        :capacity(m),observed(h.names.size()),starts(h.starts),length(h.edges),hits(length+1) {
        if (observed>capacity) throw std::invalid_argument("Insufficient sign capacity");
        for (auto const& next:rotations(m)) {
            unsigned good=0;
            for (unsigned j=0;j<m;++j) good+=h.steps[j][next[j]];
            ++hits[good];
        }
    }

    double likelihood(double error) const {
        if (!starts) return 1;
        double low=error/capacity,high=(1-error)+low;
        double total=0;
        for (unsigned i=0;i<=length;++i) if (hits[i])
            total+=hits[i]*std::pow(high,i)*std::pow(low,length-i);
        return total/std::pow(capacity,starts-1)/factorial(capacity-observed);
    }
};

using Report=std::vector<Profile>;

inline Report profiles(std::vector<std::pair<std::string,std::string>> const& messages,Counts const& capacity) {
    std::array<History,26> data{};
    std::array<char,128> key{};
    for (auto const& [s,text]:messages) {
        if (s.size()!=text.size()) throw std::invalid_argument("One letter per sign is required");
        std::array<std::string,26> parts;
        for (size_t j=0;j<text.size();++j) {
            auto& c=key.at(s[j]);
            if (c && c!=text[j]) throw std::invalid_argument("Conflicting sign assignment");
            c=text[j];
            parts.at(c-'A')+=s[j];
        }
        for (size_t i=0;i<26;++i) data[i].add(parts[i]);
    }
    Report result;
    for (size_t i=0;i<26;++i) if (data[i].starts) result.emplace_back(capacity[i],data[i]);
    return result;
}

inline double logScore(Report const& model,double error) {
    double value=0;
    for (auto const& q:model) value+=std::log(q.likelihood(error));
    return value;
}

struct Estimate {
    double error{},score=-std::numeric_limits<double>::infinity();
    unsigned lower=100,upper=1;
    std::array<double,100> scores{};
};

inline Estimate fit(Report const& model) {
    Estimate out;
    for (unsigned j=1;j<=100;++j) {
        double error=j/100.0;
        auto s=logScore(model,error);
        out.scores[j-1]=s;
        if (s>out.score) {
            out.error=error;
            out.score=s;
        }
    }
    for (unsigned j=1;j<=100;++j) if (out.scores[j-1]>=out.score-2) {
        out.lower=std::min(out.lower,j);
        out.upper=j;
    }
    return out;
}

inline Estimate fitted(std::string const& code) {
    auto message=read_solution(code);
    auto seq=message.window(0,message.size());
    return fit(profiles({{seq.cipher,seq.literal}},inventory(code)));
}
}
