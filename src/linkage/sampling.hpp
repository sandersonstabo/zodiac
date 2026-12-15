#pragma once

#include "evidence.hpp"
#include "scenarios.hpp"

namespace linkage {

using Random = std::mt19937_64;

inline double uniform(Random& gen) {
    return static_cast<double>(gen() >> 11) * 0x1.0p-53;
}

inline size_t select(double const* cdf, size_t length, Random& gen) {
    double q = uniform(gen) * cdf[length-1];
    return std::upper_bound(cdf,cdf+length-1,q) - cdf;
}

struct Prior {
    int n;
    size_t each;
    Tensor density_x;
    std::vector<double> tail, head, prefix_mass;

    Prior(Tensor normalized, Model const& m)
        : n(m.base), each(cells(n,3)), density_x(std::move(normalized)), tail(density_x.size),
          head(n*n), prefix_mass(n*n) {
        if (density_x.axes != signature || density_x.size != cells(n,5))
            throw std::invalid_argument("Expected projection onto the five shared signs");
        for (size_t i = 0; i < head.size(); ++i) {
            auto start = i*each;
            long double sum = 0;
            for (size_t j = 0; j < each; ++j) {
                sum += density_x.data[start+j];
                tail[start+j] = sum;
            }
            prefix_mass[i] = sum;
            head[i] = (i ? head[i-1] : 0) + sum;
        }
        if (std::abs(head.back()-1) > 1e-7) throw std::invalid_argument("Unnormalized short side");
        density(density_x,m);
    }

    size_t sample(Random& gen) const {
        auto block = select(head.data(),head.size(),gen);
        auto start = block*each;
        return start + select(tail.data()+start,each,gen);
    }
};

struct Mixture {
    double base, paired, observed, spread;

    void check() const {
        if (!(base > 0) || paired < 0 || observed < 0 || spread < 0 ||
            !(std::abs(base + paired + observed + spread - 1) < 1e-12))
            throw std::invalid_argument("Invalid sampling mixture");
    }
};

inline constexpr Mixture guided{0.4,0.15,0.05,0.4};
inline constexpr Mixture unguided{1,0,0,0};

struct Draw {
    std::array<int,64> values{};
    std::array<double,64> chance{};
    double repeats{1};
};

inline Draw generate(Prior const& x, Model const& m, Sites const& y, Mixture mix, Random& gen) {
    Draw d;
    d.values.fill(-1);
    double method = uniform(gen);
    if (method >= mix.base) {
        size_t number = x.sample(gen);
        d.values[y.at[0]] = number / (x.each*m.base);
        d.values[y.at[1]] = number / x.each % m.base;
        if (method >= mix.base + mix.paired) {
            auto index = method < mix.base + mix.paired + mix.observed ? y.direct :
                std::uniform_int_distribution<size_t>(0,y.assignments.size()-1)(gen);
            auto [a,b,c] = y.assignments[index];
            d.values[y.at[c]] = number % m.base;
            d.values[y.at[b]] = number / m.base % m.base;
            d.values[y.at[a]] = number / (m.base*m.base) % m.base;
        }
    }
    size_t context = 0;
    auto modulus = m.probabilities[m.degree].size() / m.base;
    for (size_t i = 0; i < y.sequence.size(); ++i) {
        auto width = std::min(i+1,size_t(m.degree));
        double const* distribution = m.probabilities[width].data() + context*m.base;
        auto& v = d.values[i];
        if (y.precedes[i] != i) {
            v = d.values[y.precedes[i]];
            d.repeats *= distribution[v] / m.prior(v);
        } else if (v < 0) {
            auto p = uniform(gen);
            v = 0;
            while (v+1 < m.base && p >= distribution[v]) {
                p -= distribution[v];
                ++v;
            }
        }
        d.chance[i] = distribution[v];
        context = (context*m.base + v) % modulus;
    }
    return d;
}

struct Likelihood {
    std::vector<double> ratio;
    std::vector<uint32_t> variety;
    double conditional{}, designated{}, average{};

    explicit Likelihood(size_t terms) : ratio(terms), variety(terms) {}

    void evaluate(Prior const& x, Model const& m, Sites const& y, Draw const& d) {
        auto n = m.base;
        auto left = y.at[0], right = y.at[1];
        auto row = d.values[left]*n + d.values[right];
        auto common = (1u << d.values[left]) | (1u << d.values[right]);
        auto divisor = 1 / (d.chance[left] * d.chance[right]);
        conditional = x.prefix_mass[row] * divisor;
        auto fixed = m.prior(d.values[left]) * m.prior(d.values[right]) * divisor;
        double const* weights = x.density_x.data.get() + row*x.each;
        alignas(64) int ids[32]{};
        alignas(64) double adjusted[32]{};
        for (size_t k = 2; k < y.at.size(); ++k) {
            auto pos = y.at[k];
            ids[k] = d.values[pos];
            adjusted[k] = m.prior(ids[k]) / d.chance[pos];
        }
        double total = 0;
        #pragma omp simd reduction(+:total)
        for (size_t j = 0; j < y.assignments.size(); ++j) {
            auto [a,b,c] = y.assignments[j];
            size_t word = (ids[a]*n+ids[b])*n+ids[c];
            double value = weights[word];
            ratio[j] = value;
            total += value*adjusted[a]*adjusted[b]*adjusted[c];
            variety[j] = std::popcount(common | (1u << ids[a]) | (1u << ids[b]) | (1u << ids[c]));
        }
        auto [a,b,c] = y.assignments[y.direct];
        designated = fixed*ratio[y.direct]*adjusted[a]*adjusted[b]*adjusted[c];
        average = fixed*total/y.assignments.size();
    }

    double relative(Mixture m) const {
        return m.base + m.paired*conditional + m.observed*designated + m.spread*average;
    }
};

struct Accumulator {
    size_t count{};
    double sum{}, squared{}, peak{};
    std::vector<double> weighted, varied, diagonal;

    explicit Accumulator(size_t terms) : weighted(terms), varied(terms), diagonal(terms) {}

    void add(Likelihood const& values, double weight) {
        ++count;
        sum += weight;
        squared += weight*weight;
        peak = std::max(peak,weight);
        #pragma omp simd
        for (size_t i = 0; i < weighted.size(); ++i) {
            auto score = values.ratio[i]*weight;
            weighted[i] += score;
            if (values.variety[i] >= 4) varied[i] += score;
            if (values.variety[i] == 1) diagonal[i] += score;
        }
    }

    void append(Accumulator const& other) {
        count += other.count;
        sum += other.sum;
        squared += other.squared;
        peak = std::max(peak,other.peak);
        for (size_t i = 0; i < weighted.size(); ++i) {
            weighted[i] += other.weighted[i];
            varied[i] += other.varied[i];
            diagonal[i] += other.diagonal[i];
        }
    }
};

inline Accumulator sample(Prior const& x, Model const& m, Sites const& y, Mixture mix,
                          uint64_t seed, size_t steps) {
    mix.check();
    Random gen(seed);
    Likelihood values(y.assignments.size());
    Accumulator result(y.assignments.size());
    for (size_t step = 0; step < steps; ++step) {
        auto d = generate(x,m,y,mix,gen);
        values.evaluate(x,m,y,d);
        result.add(values,d.repeats/values.relative(mix));
    }
    return result;
}

}
