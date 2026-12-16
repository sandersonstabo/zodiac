#pragma once

#include "../fills/sequence.hpp"
#include "catalog.hpp"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <memory>

namespace turns {
using namespace phrasing;
inline constexpr std::string_view rules[3]={"separate","adjacent","prompted"};

struct Tally {
    uint64_t count{},better{},ties{},bestText{};
    long double sum{},tail{};
    double best{};

    void include(double p,double reference,uint64_t code) {
        ++count;
        better+=p>reference;
        ties+=p==reference;
        sum+=p;
        if (p<=reference) tail+=p;
        if (p>best) {
            best=p;
            bestText=code;
        }
    }

    void combine(Tally const& r) {
        count+=r.count;
        better+=r.better;
        ties+=r.ties;
        sum+=r.sum;
        tail+=r.tail;
        if (r.best>best || (r.best==best && r.bestText<bestText)) {
            best=r.best;
            bestText=r.bestText;
        }
    }
};

struct Weights {
    Block first{shortId("IS"),shortId("NOT"),true};
    Block second{shortId("NOT"),shortId("MAN"),false};
    std::vector<Mass> x,y;

    explicit Weights(Chain const& chain): x(firstSize),y(secondSize) {
        #pragma omp parallel for
        for (size_t i=0;i<x.size();++i) x[i]=sum(chain,first,letters(i,3));
        #pragma omp parallel for
        for (size_t i=0;i<y.size();++i) y[i]=sum(chain,second,letters(i,4));
    }

    double operator()(uint64_t id,unsigned k) const {
        return x[id/secondSize][k]*y[id%secondSize][k];
    }
};
}
