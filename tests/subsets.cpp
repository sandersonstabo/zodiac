#include "../src/linkage/subsets.hpp"

#include <cassert>
#include <random>

namespace {
using namespace linkage;

double factor(unsigned mask, size_t i, size_t j, Model const& m) {
    double result = 1;
    for (int b = 4; b >= 0; --b) {
        if (mask & (1u << b)) {
            if (i%m.base != j%m.base) return 0;
            result /= m.prior(i%m.base);
        }
        i /= m.base;
        j /= m.base;
    }
    return result;
}
}

int main() {
    using namespace linkage;
    Model m(3,1);
    m.probabilities[1] = {.3,.1,.6};
    m.validate();
    Tensor x(std::string(signature),3), y(std::string(signature),3);
    std::mt19937_64 engine(904410111);
    for (size_t i = 0; i < x.size; ++i) {
        x.data[i] = 1+engine()%1000;
        y.data[i] = 1+engine()%1000;
    }
    x.normalize();
    y.normalize();
    Decomposition profile(x,y,m);
    for (unsigned mask = 0; mask < 32; ++mask) {
        double expected = 0;
        for (size_t i = 0; i < x.size; ++i)
            for (size_t j = 0; j < y.size; ++j)
                expected += x.data[i] * y.data[j] * factor(mask,i,j,m);
        double sum = 0;
        for (unsigned k = 0; k <= mask; ++k)
            if ((mask&k) == k) sum += profile.parts[k].bits;
        assert(std::abs(profile.parts[mask].weight - expected) < 1e-11);
        assert(std::abs(sum-std::log2(expected)) < 1e-11);
    }
    double amount = 0;
    for (int i = 0; i < 5; ++i) amount += profile.share(i);
    assert(std::abs(std::log2(ratio(x,y,m))-amount) < 1e-11);
    auto top = peaks(x,y,m,7);
    double before = 1e15;
    for (auto v : top) {
        assert(v.weight <= before);
        auto i = v.index;
        assert(std::abs(v.weight-x.data[i]*y.data[i]*factor(31,i,i,m)) < 1e-12);
        before = v.weight;
    }
    for (size_t i = 0; i < x.size; ++i) {
        double value = x.data[i]*y.data[i]*factor(31,i,i,m);
        if (value > before) assert(std::ranges::find(top,i,&Peak::index) != top.end());
    }
}
