#pragma once

#include "tensor.hpp"

#include <bit>

namespace linkage {
inline size_t reindex(size_t index, int base, std::array<size_t, 5> const& steps) {
    size_t out = 0;
    for (int k = 4; k >= 0; --k) {
        out += steps[k] * (index % base);
        index /= base;
    }
    return out;
}

inline Tensor marginal(Tensor const& x, char omitted, int base) {
    std::string axes = x.axes;
    if (axes.size() != 5 || !x.contains(omitted)) throw std::invalid_argument("Invalid omitted label");
    std::erase(axes, omitted);
    Tensor result(axes, base);
    auto stride = x.stride(omitted, base);
    #pragma omp parallel for schedule(static) if(result.size > 50000)
    for (size_t k = 0; k < result.size; ++k) {
        auto offset = k % stride + k / stride * base * stride;
        double v = 0;
        for (int a = 0; a < base; ++a) v += x.data[offset + a * stride];
        result.data[k] = v;
    }
    return result;
}

inline double ratio(Tensor const& x, Tensor const& y, Model const& model) {
    if (x.axes != y.axes || x.size != y.size) throw std::invalid_argument("Projection mismatch");
    double total = 0;
    #pragma omp parallel for reduction(+:total) schedule(static) if(x.size > 50000)
    for (size_t k = 0; k < x.size; ++k) {
        double prior = 1;
        auto id = k;
        for (size_t i = 0; i < x.axes.size(); ++i) {
            prior *= model.prior(id % model.base);
            id /= model.base;
        }
        total += x.data[k] * y.data[k] / prior;
    }
    return total;
}

inline void density(Tensor& x, Model const& model) {
    #pragma omp parallel for schedule(static) if(x.size > 50000)
    for (size_t k = 0; k < x.size; ++k) {
        double prior = 1;
        auto id = k;
        for (size_t i = 0; i < x.axes.size(); ++i) {
            prior *= model.prior(id % model.base);
            id /= model.base;
        }
        x.data[k] /= prior;
    }
}

inline std::string decode(size_t index, int n, int width) {
    std::string result(width, 'A');
    for (int i = width - 1; i >= 0; --i) {
        result[i] += index % n;
        index /= n;
    }
    return result;
}

struct Concentration {
    std::array<double, 6> weights{};
    std::array<double, 6> peak{};
    std::array<size_t, 6> index{};
};

inline Concentration summarize(Tensor const& density, Tensor const& y, int base) {
    if (density.axes != signature || y.axes != signature) throw std::invalid_argument("Wrong labels");
    Concentration result;
    for (size_t i = 0; i < y.size; ++i) {
        auto k = i;
        uint32_t mask = 0;
        for (int j = 0; j < 5; ++j) {
            mask |= 1U << (k % base);
            k /= base;
        }
        int count = std::popcount(mask);
        double weight = density.data[i] * y.data[i];
        result.weights[count] += weight;
        if (weight > result.peak[count]) {
            result.peak[count] = weight;
            result.index[count] = i;
        }
    }
    return result;
}

inline std::vector<std::string> permutations() {
    std::string ids(signature);
    std::ranges::sort(ids);
    std::vector<std::string> all;
    do all.push_back(ids); while (std::next_permutation(ids.begin(), ids.end()));
    return all;
}

inline std::vector<double> permute(Tensor const& density, Tensor const& y, int base) {
    if (density.axes != signature || y.axes != signature) throw std::invalid_argument("Wrong labels");
    auto assignments = permutations();
    std::vector<double> output(assignments.size());
    #pragma omp parallel for schedule(dynamic) if(y.size > 50000)
    for (size_t i = 0; i < output.size(); ++i) {
        auto const& order = assignments[i];
        std::array<size_t, 5> steps{};
        for (size_t j = 0; j < 5; ++j) steps[j] = cells(base, 4 - order.find(signature[j]));
        std::array<size_t, 26 * 26> prefix{};
        for (int k = 0; k < base * base; ++k)
            prefix[k] = (k / base) * steps[0] + (k % base) * steps[1];
        size_t span = cells(base, 3);
        std::vector<size_t> positions(span);
        for (size_t k = 0; k < span; ++k) positions[k] = reindex(k, base, steps);
        double value = 0;
        for (int k = 0; k < base * base; ++k) {
            auto const* a = density.data.get() + prefix[k];
            auto const* b = y.data.get() + k * span;
            double partial = 0;
            #pragma omp simd reduction(+:partial)
            for (size_t j = 0; j < span; ++j) partial += a[positions[j]] * b[j];
            value += partial;
        }
        output[i] = value;
    }
    return output;
}
}
