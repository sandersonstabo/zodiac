#pragma once

#include "tensor.hpp"

#include <bit>
#include <unordered_map>

namespace linkage {
using Mask = uint32_t;

struct Graph {
    std::array<Mask, 32> neighbors{};
    Mask free{};

    void join(Mask clique) {
        for (Mask x = clique; x; x &= x - 1)
            neighbors[std::countr_zero(x)] |= clique ^ (x & -x);
    }

    void remove(int vertex) {
        auto linked = neighbors[vertex];
        join(linked);
        for (Mask x = linked; x; x &= x - 1) neighbors[std::countr_zero(x)] &= ~(1U << vertex);
        neighbors[vertex] = 0;
        free &= ~(1U << vertex);
    }

    int added(int vertex) const {
        auto clique = neighbors[vertex];
        int edges = 0;
        for (Mask x = clique; x; x &= x - 1)
            edges += std::popcount((x & (x - 1)) & ~neighbors[std::countr_zero(x)]);
        return edges;
    }
};

struct Plan {
    std::string path;
    uint64_t work = UINT64_MAX;
    int width{};
};

class Planner {
    std::unordered_map<Mask, uint64_t> best;
    int limit, n;
    Plan result;
    std::string current, names;

    struct Move {
        int degree{}, fill{}, vertex{};
    };

    void visit(Graph const& graph, uint64_t work, int width) {
        if (work >= result.work) return;
        if (!graph.free) {
            result = {current, work, width};
            return;
        }
        if (int(best.size()) >= limit) return;
        auto [it, fresh] = best.try_emplace(graph.free, work);
        if (!fresh && it->second <= work) return;
        it->second = work;
        std::array<Move, 32> choices;
        int count = 0;
        uint64_t lower = work;
        for (auto todo = graph.free; todo; todo &= todo - 1) {
            int v = std::countr_zero(todo), k = std::popcount(graph.neighbors[v]);
            if (k < 8) choices[count++] = {k, graph.added(v), v};
            lower += cells(n, 1);
        }
        if (!count || lower >= result.work) return;
        std::sort(choices.begin(), choices.begin() + count, [](auto a, auto b) {
            return std::tie(a.degree, a.fill, a.vertex) < std::tie(b.degree, b.fill, b.vertex);
        });
        for (int i = 0; i < count; ++i) {
            auto [degree, extra, v] = choices[i];
            auto next = work + cells(n, degree + 1);
            if (next >= result.work) break;
            auto child = graph;
            child.remove(v);
            current += names[v];
            visit(child, next, std::max(width, degree + 1));
            current.pop_back();
            if (!extra || int(best.size()) >= limit) break;
        }
    }

public:
    explicit Planner(int budget, int base) : limit(budget), n(base) {}

    Plan choose(std::string_view text, std::string_view retained, int span, char freeze = 0) {
        best.clear();
        result = {};
        current.clear();
        names = text;
        std::ranges::sort(names);
        names.erase(std::unique(names.begin(), names.end()), names.end());
        if (names.size() > 31 || retained.size() > names.size() || span < 1 || span > 5)
            throw std::invalid_argument("Unsupported graph");
        auto to_set = [&](std::string_view s) {
            Mask labels = 0;
            for (auto c : s) {
                auto i = names.find(c);
                if (i == std::string::npos) throw std::invalid_argument("Absent sign");
                labels |= 1U << i;
            }
            return labels;
        };
        Graph graph;
        graph.free = to_set(text) & ~to_set(retained);
        if (freeze && retained.find(freeze) == std::string_view::npos)
            throw std::invalid_argument("Only retained positions can be fixed");
        Mask live = freeze ? ~(1U << names.find(freeze)) : ~0U;
        graph.join(to_set(retained) & live);
        for (size_t i = 0; i < text.size(); ++i) graph.join(to_set(context(text, i, span)) & live);
        visit(graph, 0, 0);
        if (result.work == UINT64_MAX) throw std::runtime_error("No bounded contraction order");
        return result;
    }
};

inline std::vector<std::string> triples(std::string_view signs) {
    std::string capitals;
    for (char c : signs)
        if (c >= 'A' && c <= 'Z' && std::ranges::count(signs, c) == 1) capitals += c;
    std::ranges::sort(capitals);
    std::vector<std::string> values;
    for (auto a : capitals)
        for (auto b : capitals)
            for (auto c : capitals)
                if (a < b && b < c) values.push_back(std::string("[z") + a + b + c);
    return values;
}

struct Strategy {
    Plan order;
    char sliced{};

    explicit Strategy(std::string_view text, std::string_view labels, Model const& model) {
        order = Planner(3000, model.base).choose(text, labels, model.degree);
        if (order.width >= 8) order = Planner(100000, model.base).choose(text, labels, model.degree);
        if (order.width < 8) return;
        Plan best;
        for (auto c : labels) {
            auto p = Planner(10000, model.base).choose(text, labels, model.degree, c);
            if (p.width < 8 && p.work < best.work) {
                sliced = c;
                best = p;
            }
        }
        if (!sliced) throw std::logic_error("No affordable order");
        order = best;
        order.work *= model.base;
    }

    Tensor compute(std::string_view text, std::string const& labels, Model const& model) const {
        auto path = order.path + labels;
        if (!sliced) return project(text, path, order.path.size(), model);
        Tensor out(labels, model.base);
        auto step = out.stride(sliced, model.base);
        for (int i = 0; i < model.base; ++i) {
            auto partial = project(text, path, order.path.size(), model, sliced, i);
            for (size_t k = 0; k < partial.size; ++k)
                out.data[(k / step * model.base + i) * step + k % step] = partial.data[k];
        }
        return out;
    }
};

}
