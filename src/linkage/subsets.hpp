#pragma once

#include "evidence.hpp"

namespace linkage {
struct Component {
    double weight{}, bits{};
    std::string axes;
};

struct Decomposition {
    std::array<Component,32> parts;

    void project(Tensor const& x, Tensor const& y, Model const& m, unsigned mask, int start) {
        auto& part = parts.at(mask);
        part.axes = x.axes;
        part.weight = ratio(x,y,m);
        if (!(part.weight > 0)) throw std::invalid_argument("Nonpositive overlap");
        for (int i = start; i < 5; ++i) {
            auto u = marginal(x,signature[i],m.base);
            auto v = marginal(y,signature[i],m.base);
            project(u,v,m,mask ^ (1U << i),i+1);
        }
    }

    Decomposition(Tensor const& x, Tensor const& y, Model const& m) {
        if (x.axes != signature || y.axes != signature) throw std::invalid_argument("Misaligned signs");
        project(x,y,m,31,0);
        for (unsigned k = 0; k < parts.size(); ++k) {
            auto& out = parts[k];
            out.bits = std::log2(out.weight);
            for (unsigned j = 0; j < k; ++j)
                if ((k&j) == j) out.bits -= parts[j].bits;
        }
    }

    double share(int position) const {
        double amount = 0;
        for (unsigned k = 1; k < parts.size(); ++k)
            if (k & (1U << position)) amount += parts[k].bits/std::popcount(k);
        return amount;
    }
};

struct Peak {
    double weight{};
    size_t index{};

    auto operator<=>(Peak const& other) const {
        if (weight != other.weight) return weight <=> other.weight;
        return std::partial_ordering(other.index <=> index);
    }
};

inline std::vector<Peak> peaks(Tensor const& x, Tensor const& y, Model const& m, size_t count) {
    if (x.axes != y.axes || !count) throw std::invalid_argument("Invalid peaks request");
    std::vector<Peak> best;
    best.reserve(std::min(count,x.size));
    for (size_t i = 0; i < x.size; ++i) {
        auto k = i;
        double prior = 1;
        for (size_t j = 0; j < x.axes.size(); ++j) {
            prior *= m.prior(k % m.base);
            k /= m.base;
        }
        Peak p{x.data[i]*y.data[i]/prior,i};
        if (best.size() == count) {
            if (!(best.front() < p)) continue;
            std::pop_heap(best.begin(),best.end(),std::greater<>{});
            best.pop_back();
        }
        best.push_back(p);
        std::push_heap(best.begin(),best.end(),std::greater<>{});
    }
    std::sort_heap(best.begin(),best.end(),std::greater<>{});
    return best;
}
}
