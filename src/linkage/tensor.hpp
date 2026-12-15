#pragma once

#include "model.hpp"
#include "simd.hpp"
#include "storage.hpp"

#include <memory>
#include <string>

namespace linkage {
inline constexpr std::string_view signature = "[zAEM";

inline std::string subset(std::string_view order, std::string_view included) {
    std::string result;
    for (char c : order)
        if (included.find(c) != std::string_view::npos) result += c;
    return result;
}

struct Tensor {
    std::string axes;
    size_t size;
    Storage data;

    Tensor(std::string labels, int base)
        : axes(std::move(labels)), size(cells(base, axes.size())), data(allocate(size)) {}

    bool contains(char c) const {
        return axes.find(c) != std::string::npos;
    }

    size_t stride(char c, int n) const {
        size_t pos = axes.find(c);
        return pos == std::string::npos ? 0 : cells(n, axes.size() - 1 - pos);
    }

    double normalize() {
        double total = 0;
        #pragma omp parallel for reduction(+:total) schedule(static) if(size >= 1000000)
        for (size_t i = 0; i < size; ++i) total += data[i];
        if (!(total > 0) || !std::isfinite(total)) throw std::logic_error("Invalid total weight");
        #pragma omp parallel for schedule(static) if(size >= 1000000)
        for (size_t i = 0; i < size; ++i) data[i] /= total;
        return total;
    }
};

inline Tensor local(std::string_view order, std::string_view context, bool repeated, Model const& model) {
    auto n = model.base;
    Tensor term(subset(order, context), n);
    auto const& table = model.probabilities.at(context.size());
    std::array<size_t, 5> coefficients{};
    for (size_t i = 0; i < context.size(); ++i)
        coefficients.at(term.axes.find(context[i])) += cells(n, context.size() - 1 - i);
    auto stride = term.stride(context.back(), n);
    #pragma omp parallel for schedule(static) if(term.size >= 1000000)
    for (size_t k = 0; k < term.size; ++k) {
        size_t index = 0, item = k;
        for (int j = int(term.axes.size()) - 1; j >= 0; --j) {
            index += coefficients[j] * (item % n);
            item /= n;
        }
        term.data[k] = table[index] / (repeated ? model.prior(k / stride % n) : 1);
    }
    return term;
}

struct Locator {
    double const* start;
    size_t pivot;
    std::array<size_t, 6> steps{};

    Locator(Tensor const& term, std::string_view outer, char removed, int n)
        : start(term.data.get()), pivot(term.stride(removed, n)) {
        for (size_t i = 0; i < outer.size(); ++i) steps.at(i) = term.stride(outer[i], n);
    }

    double const* locate(std::array<int, 6> const& offset, int d) const {
        auto p = start;
        for (int k = 0; k < d; ++k) p += steps[k] * offset[k];
        return p;
    }
};

inline Tensor contract(std::string_view order, std::vector<Tensor> const& factors, char pivot, int base) {
    std::string active;
    for (auto const& input : factors) active += input.axes;
    auto output = subset(order, active);
    if (pivot) std::erase(output, pivot);
    if (output.size() > 6 || factors.size() > 48) throw std::length_error("Contraction exceeds working limit");
    Tensor result(output, base);
    std::string outer = output;
    char column = 0;
    if (!outer.empty()) {
        column = outer.back();
        outer.pop_back();
    }
    int lanes = column ? base : 1, summed = pivot ? base : 1, d = int(outer.size());
    std::vector<Locator> scalars, vectors;
    for (auto const& t : factors) {
        if (column && t.contains(column)) {
            if (t.axes.back() != column) throw std::logic_error("Bad axis order");
            vectors.emplace_back(t, outer, pivot, base);
        } else {
            scalars.emplace_back(t, outer, pivot, base);
        }
    }
    auto blocks = result.size / lanes;
    #pragma omp parallel for schedule(static) if(blocks >= 4096)
    for (size_t z = 0; z < blocks; ++z) {
        std::array<int, 6> offset{};
        auto index = z;
        for (int a = d - 1; a >= 0; --a) {
            offset[a] = index % base;
            index /= base;
        }
        std::array<Axis, 48> sv, vv;
        for (size_t i = 0; i < scalars.size(); ++i) sv[i] = {scalars[i].locate(offset, d), scalars[i].pivot};
        for (size_t i = 0; i < vectors.size(); ++i) vv[i] = {vectors[i].locate(offset, d), vectors[i].pivot};
        if (lanes == 26 && summed == 26 &&
            packed(result.data.get()+z*26,sv.data(),scalars.size(),vv.data(),vectors.size())) continue;
        alignas(64) double accumulator[32]{};
        for (int j = 0; j < summed; ++j) {
            double value = 1;
            for (size_t i = 0; i < scalars.size(); ++i) value *= sv[i].row[j * sv[i].increment];
            alignas(64) double row[32];
            std::fill_n(row, lanes, value);
            for (size_t i = 0; i < vectors.size(); ++i) {
                auto const* weights = vv[i].row + j * vv[i].increment;
                #pragma omp simd
                for (int k = 0; k < lanes; ++k) row[k] *= weights[k];
            }
            #pragma omp simd
            for (int k = 0; k < lanes; ++k) accumulator[k] += row[k];
        }
        std::copy_n(accumulator, lanes, result.data.get() + z * lanes);
    }
    return result;
}

inline std::string context(std::string_view signs, size_t i, int width) {
    auto length = std::min<size_t>(width, i + 1);
    return std::string(signs.substr(i + 1 - length, length));
}

inline Tensor fix(Tensor const& input, char axis, int value, int base) {
    auto step = input.stride(axis, base);
    if (!step || value < 0 || value >= base) throw std::invalid_argument("Invalid slice");
    auto labels = input.axes;
    std::erase(labels, axis);
    Tensor result(labels, base);
    for (size_t k = 0; k < result.size; ++k)
        result.data[k] = input.data[(k / step * base + value) * step + k % step];
    return result;
}

inline Tensor project(std::string_view signs, std::string_view order, int hidden, Model const& model,
                      char freeze = 0, int value = 0) {
    if (hidden < 0 || size_t(hidden) > order.size() || order.empty()) throw std::invalid_argument("Invalid hidden count");
    for (auto c : signs)
        if (std::ranges::count(order, c) != 1) throw std::invalid_argument("Missing or repeated sign");
    for (auto c : order)
        if (signs.find(c) == std::string_view::npos) throw std::invalid_argument("Spurious sign");
    std::vector<Tensor> terms;
    if (freeze && order.find(freeze) < size_t(hidden)) throw std::invalid_argument("Cannot condition a hidden axis");
    for (size_t i = 0; i < signs.size(); ++i) {
        auto term = local(order, context(signs, i, model.degree), signs.find(signs[i]) != i, model);
        if (freeze && term.contains(freeze)) term = fix(term, freeze, value, model.base);
        terms.push_back(std::move(term));
    }
    for (int i = 0; i < hidden; ++i) {
        std::vector<Tensor> selected, residual;
        for (auto& term : terms)
            (term.contains(order[i]) ? selected : residual).push_back(std::move(term));
        residual.push_back(contract(order, selected, order[i], model.base));
        terms = std::move(residual);
    }
    return contract(order, terms, 0, model.base);
}

inline std::string elimination(std::string_view text, Model const& model) {
    auto trial = std::string("0KN");
    std::string best;
    double minimum = 1e100;
    do {
        std::string order = trial + std::string(signature);
        std::vector<std::string> terms;
        for (size_t k = 0; k < text.size(); ++k) terms.push_back(context(text, k, model.degree));
        double cost = 0;
        for (auto c : trial) {
            std::string active;
            std::vector<std::string> residual;
            for (auto const& t : terms) {
                if (t.find(c) != std::string::npos) active += t;
                else residual.push_back(t);
            }
            auto axes = subset(order, active);
            cost += std::pow(model.base, axes.size());
            std::erase(axes, c);
            residual.push_back(axes);
            terms = std::move(residual);
        }
        if (cost < minimum) {
            minimum = cost;
            best = order;
        }
    } while (std::next_permutation(trial.begin(), trial.end()));
    return best;
}

inline Tensor short_side(std::string_view text, Model const& model) {
    return project(text, elimination(text, model), 3, model);
}

inline Tensor long_side(std::string_view text, Model const& model) {
    if (model.degree > 3 || text != "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9")
        throw std::invalid_argument("Long exact plan requires printed Z32 and at most trigram context");
    std::string order = model.degree < 3 ? "L#%68?DFGHJPRTVWXfjk|9CO" : "WPL#|J%HjVDF6XGTR8f?9COk";
    return project(text, order + std::string(signature), order.size(), model);
}
}
