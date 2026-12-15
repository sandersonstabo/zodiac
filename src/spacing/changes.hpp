#pragma once

#include "solver.hpp"
#include <numeric>

namespace spacing {
using Amendments = std::array<Number,26>;

struct Revisions {
    Counts mass;
    std::vector<Amendments> ways;
};

class Editor {
    Store store;
    std::array<std::unordered_map<std::string,std::vector<Difference>>,4> memory;

    std::vector<Difference> const& differences(Part p, std::string_view text) {
        auto& table = memory[size_t(p)];
        std::string key(text);
        auto found = table.find(key);
        if (found != table.end()) return found->second;
        auto change = store.index(p,text.size()).neighbors(text);
        return table.emplace(std::move(key),std::move(change)).first->second;
    }

public:
    explicit Editor(Corpus const& corpus) : store(corpus) {}

    Revisions revise(std::string_view text) {
        size_t n = text.size();
        if (!n || n > maximum || !std::ranges::all_of(text,capital))
            throw std::invalid_argument("Expected complete passage");
        std::vector<Number> before(n+1), after(n+1);
        before[0] = 1;
        after[n] = 1;
        std::vector<Number> arcs(n*n);
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = i+1; j <= n; ++j) {
                auto hits = store.query(part(i,j,n),text.substr(i,j-i));
                auto& weight = arcs[i*n+j-1];
                weight = store.factor(j-i)*hits.equal;
                before[j] += before[i]*weight;
            }
        }
        Revisions result{{},std::vector<Amendments>(n)};
        for (size_t i = n; i-- > 0;) {
            for (size_t j = i+1; j <= n; ++j) {
                after[i] += arcs[i*n+j-1]*after[j];
                if (!before[i] || !after[j]) continue;
                auto const& choices = differences(part(i,j,n),text.substr(i,j-i));
                if (choices.empty()) continue;
                Number scale = before[i]*after[j]*store.factor(j-i);
                for (auto const& alt : choices)
                    result.ways[i+alt.position][alt.letter-'A'] += scale*alt.weight;
            }
        }
        result.mass.literal = after[0];
        for (auto const& row : result.ways)
            for (auto const& weight : row) result.mass.error += weight;
        Window reference(store,text);
        auto const& target = reference.paths().total;
        if (before[n] != after[0] || after[0] != target.literal || result.mass.error != target.error)
            throw std::logic_error("Edit total differs from channel");
        return result;
    }
};
}
