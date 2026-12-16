#pragma once

#include "wheel.hpp"
#include <utility>

namespace emission {
constexpr unsigned width=limit+1;
struct Distribution {
    unsigned size{},seen{},last=limit;
    std::array<std::array<uint8_t,limit>,limit> count{};
    std::array<double,width> chance{};
    std::array<uint32_t,width> children{};
    uint32_t reset{};
    double fresh{};

    void predict(double noise,std::vector<Slots> const& cycles) {
        double low=noise/size,high=1-noise+low;
        if (last==limit || noise==1 || size==1) {
            std::fill_n(chance.begin(),seen,1./size);
            chance[seen]=double(size-seen)/size;
        } else {
            double sum=0;
            std::array<double,46> powers;
            unsigned edges=0;
            for (unsigned j=0;j<seen;++j) for (unsigned k=0;k<seen;++k) edges+=count[j][k];
            powers[0]=1;
            for (unsigned j=1;j<=edges;++j) powers[j]=powers[j-1]*(high/low);
            for (auto const& next:cycles) {
                unsigned score=0;
                for (unsigned j=0;j<seen;++j) score+=count[j][next[j]];
                double p=powers[score];
                chance[std::min<unsigned>(seen,next[last])]+=p;
                sum+=p;
            }
            for (unsigned j=0;j<=seen;++j)
                chance[j]=(1-noise)*chance[j]/sum+low*(j==seen?size-seen:1);
        }
        fresh=chance[seen];
    }
};

class Wheels {
    double noise;
    std::array<std::vector<Slots>,width> order;
    std::vector<Distribution> states;
    std::array<uint32_t,width> rootIndex{};
    std::array<std::array<uint32_t,width>,width> uniform{};

    uint32_t create(Distribution x) {
        if (noise==1 || x.size==1) {
            auto n=uniform[x.size][x.seen];
            if (n) return n;
            uniform[x.size][x.seen]=states.size();
            x.last=limit;
        }
        x.predict(noise,order[x.size]);
        auto id=states.size();
        if (x.last==limit) x.reset=id;
        states.push_back(std::move(x));
        return id;
    }

public:
    explicit Wheels(double e) : noise(e),states(1) {
        if (e<0.01 || e>1) throw std::invalid_argument("Noise must be in [0.01,1]");
        for (unsigned m=1;m<=limit;++m) {
            if (noise!=1) order[m]=rotations(m);
            rootIndex[m]=create(Distribution{m});
        }
    }

    size_t size() const { return states.size(); }
    uint32_t root(unsigned m) const { return rootIndex.at(m); }
    Distribution const& operator[](uint32_t index) const { return states[index]; }
    uint32_t step(uint32_t state,unsigned observed) {
        auto child=states[state].children[observed];
        if (child) return child;
        auto const& at=states[state];
        if (observed>at.seen || observed>=at.size) throw std::logic_error("Unsupported observation");
        Distribution target{at.size,std::max(at.seen,observed+1),observed,at.count};
        if (at.last!=limit) ++target.count[at.last][observed];
        child=create(std::move(target));
        states[state].children[observed]=child;
        return child;
    }
    uint32_t restart(uint32_t state) {
        auto child=states[state].reset;
        if (child) return child;
        auto const& at=states[state];
        child=create(Distribution{at.size,at.seen,limit,at.count});
        states[state].reset=child;
        return child;
    }
};
}
