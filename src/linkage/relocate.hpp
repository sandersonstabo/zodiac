#pragma once

#include "evidence.hpp"
#include "order.hpp"

namespace linkage {
using Triple = std::array<int, 3>;
inline constexpr std::array<Triple, 6> assignments{{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}};
using Weights = std::array<std::array<double, 6>, 6>;

struct Alignments {
    std::vector<Tensor> orders;
    std::vector<uint8_t> classes;

    Alignments(Tensor const& x, int n) : classes(x.size) {
        if (x.axes != signature || x.size != cells(n, 5)) throw std::invalid_argument("Incorrect shape");
        for (auto p : assignments) orders.emplace_back(x.axes, n);
        #pragma omp parallel for schedule(static) if(x.size > 100000)
        for (size_t k = 0; k < x.size; ++k) {
            size_t v = k;
            std::array<int, 5> at{};
            uint32_t seen = 0;
            for (int j = 4; j >= 0; --j) {
                at[j] = v % n;
                seen |= 1U << at[j];
                v /= n;
            }
            classes[k] = std::popcount(seen);
            for (size_t j = 0; j < orders.size(); ++j) {
                size_t id = at[0] * n + at[1];
                for (int col : assignments[j]) id = id * n + at[col + 2];
                orders[j].data[k] = x.data[id];
            }
        }
    }

    Weights evaluate(Tensor const& y) const {
        if (y.size != classes.size()) throw std::invalid_argument("Incompatible table");
        std::array<Weights, 128> parts{};
        #pragma omp parallel for schedule(static) if(y.size > 100000)
        for (size_t b = 0; b < parts.size(); ++b) {
            auto& block = parts[b];
            auto end = y.size * (b + 1) / parts.size();
            for (size_t i = y.size * b / parts.size(); i < end; ++i) {
                auto& w = block[classes[i]];
                auto value = y.data[i];
                for (size_t j = 0; j < assignments.size(); ++j) w[j] += orders[j].data[i] * value;
            }
        }
        Weights out{};
        for (auto const& block : parts)
            for (int k = 1; k <= 5; ++k)
                for (size_t j = 0; j < assignments.size(); ++j) out[k][j] += block[k][j];
        return out;
    }
};
}
