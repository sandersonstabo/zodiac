#include "../src/linkage/sampling.hpp"

#include <cassert>

namespace {

using namespace linkage;

double assigned(Draw const& draw, Sites const& sites, Prior const& posterior, Model const& m,
                std::vector<uint32_t> const& positions) {
    size_t key = 0;
    double p = 1;
    for (auto i : positions) key = key*m.base + draw.values[i];
    if (positions.size() == 2) p = posterior.prefix_mass[key];
    else {
        p = posterior.density_x.data[key];
        for (auto i : positions) p *= m.prior(draw.values[i]);
    }
    for (uint32_t i = 0; i < sites.sequence.size(); ++i)
        if (i == sites.precedes[i] && std::ranges::find(positions,i) == positions.end())
            p *= draw.chance[i];
    return p;
}

void verify(int base, int width, std::string const& a, std::string const& b) {
    Model m(base,width);
    Random gen(84214);
    for (int i = 1; i <= width; ++i) {
        auto& p = m.probabilities[i];
        for (size_t j = 0; j < p.size(); j += base) {
            double norm = 0;
            for (int k = 0; k < base; ++k) norm += p[j+k] = 2 + gen()%9;
            for (int k = 0; k < base; ++k) p[j+k] /= norm;
        }
    }
    m.validate();
    auto prior = Strategy(a,signature,m).compute(a,std::string(signature),m);
    prior.normalize();
    Prior prepared(std::move(prior),m);
    Sites sites(b);
    Pattern pattern(b);
    auto candidates = sites.assignments.size();
    Likelihood values(candidates);
    Accumulator complete(candidates);
    double mass = 0;
    for (size_t k = 0; k < cells(base,pattern.distinct.size()); ++k) {
        auto key = decode(k,base,pattern.distinct.size());
        Draw draw;
        double raw = 1;
        for (size_t i = 0; i < b.size(); ++i) {
            draw.values[i] = key[pattern.distinct.find(b[i])]-'A';
            auto s = context(b,i,width);
            size_t idx = 0;
            for (char c : s) idx = idx*base + key[pattern.distinct.find(c)]-'A';
            auto p = m.probabilities[s.size()][idx];
            draw.chance[i] = p;
            if (sites.precedes[i] == i) raw *= p;
            else draw.repeats *= p/m.prior(draw.values[i]);
        }
        auto fix = [&](Slot option) {
            auto [i,j,l] = option;
            return assigned(draw,sites,prepared,m,{sites.at[0],sites.at[1],sites.at[i],sites.at[j],sites.at[l]});
        };
        double pair = assigned(draw,sites,prepared,m,{sites.at[0],sites.at[1]});
        double observed = fix(sites.assignments[sites.direct]);
        double mean = 0;
        for (auto option : sites.assignments) mean += fix(option)/candidates;
        values.evaluate(prepared,m,sites,draw);
        assert(std::abs(raw*values.conditional - pair) < 1e-12);
        assert(std::abs(raw*values.designated - observed) < 1e-12);
        assert(std::abs(raw*values.average - mean) < 1e-12);
        auto proposal = guided.base*raw + guided.paired*pair + guided.observed*observed + guided.spread*mean;
        mass += proposal;
        complete.add(values,proposal*draw.repeats/values.relative(guided));
    }
    assert(std::abs(mass-1) < 1e-10);
    auto empirical = sample(prepared,m,sites,guided,4546483,120000);
    auto ordinary = sample(prepared,m,sites,unguided,4546483,120000);
    for (size_t j = 0; j < candidates; ++j) {
        auto labels = sites.labels(j);
        auto result = Strategy(b,labels,m).compute(b,labels,m);
        result.axes = signature;
        double norm = result.normalize();
        assert(std::abs(norm-complete.sum) < 1e-10);
        auto exact = summarize(prepared.density_x,result,base);
        double target = std::accumulate(exact.weights.begin(),exact.weights.end(),0.0);
        assert(std::abs(complete.weighted[j]/complete.sum-target) < 1e-10);
        assert(std::abs(complete.diagonal[j]/complete.sum-exact.weights[1]) < 1e-10);
        assert(std::abs(complete.varied[j]/complete.sum-exact.weights[4]-exact.weights[5]) < 1e-10);
        assert(std::abs(empirical.weighted[j]/empirical.sum-target) < 0.03);
        assert(std::abs(ordinary.weighted[j]/ordinary.sum-target) < 0.03);
    }
}

}

int main() {
    verify(2,1,"AAzzE[M","MCCzJ[EAB");
    verify(3,3,"ABzBBAE[M","Ez[MCCJA");
    verify(4,5,"A[zEBAEM","EC[zAMC");
}
