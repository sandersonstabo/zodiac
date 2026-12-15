#pragma once

#include "edits.hpp"

#include <map>
#include <optional>
#include <vector>

namespace misprints {

struct Change {
    unsigned index{};
    char sign{};
    bool novel{};
};

inline std::vector<Change> neighbors(std::string_view input) {
    if (input.empty() || input.size() > 64) throw std::invalid_argument("Expected up to 64 signs");
    std::string seen;
    for (char c : input) {
        if (c < '!' || c > '~') throw std::invalid_argument("Expected printable signs");
        if (seen.find(c) == std::string::npos) seen += c;
    }
    char spare = '!';
    while (seen.find(spare) != std::string::npos) ++spare;
    std::vector<Change> changes;
    for (unsigned i = 0; i < input.size(); ++i) {
        for (char c : seen) if (c != input[i]) changes.push_back({i,c,false});
        changes.push_back({i,spare,true});
    }
    return changes;
}

struct Entry {
    edits::Groups letters;
    std::vector<unsigned> pools;
};

struct Pool {
    std::vector<std::string> labels;
    std::vector<size_t> sizes;
    std::vector<Entry> entries;
};

template<typename Catalog>
Pool fixed(Catalog const& groups, unsigned start, unsigned size) {
    Pool pool;
    std::map<std::string,std::vector<unsigned>> flags;
    for (auto const& [label,words] : groups) {
        size_t count = 0;
        for (auto const& word : words) {
            if (word.size() != size) continue;
            flags[word].push_back(pool.labels.size());
            ++count;
        }
        pool.labels.push_back(label);
        pool.sizes.push_back(count);
    }
    for (auto const& [word,v] : flags) pool.entries.push_back({edits::read(word,start),v});
    return pool;
}

using Pair = std::pair<unsigned,unsigned>;

struct Hit {
    bool exact{}, spelling{};
    unsigned left{}, right{}, fresh{};
    edits::Bits at{}, existing{};

    void change(Change c, unsigned split) {
        at |= edits::single(c.index);
        if (!c.novel) existing |= edits::single(c.index);
        fresh += c.novel;
        if (c.index < split) ++left;
        else ++right;
    }

    void append(Hit const& b) {
        exact |= b.exact;
        spelling |= b.spelling;
        left += b.left;
        right += b.right;
        fresh += b.fresh;
        at |= b.at;
        existing |= b.existing;
    }
};

using Hits = std::map<Pair,Hit>;

struct Feasible {
    unsigned index;
    int lower;
};

inline std::vector<Feasible> allowed(edits::Model const& model, Pool const& pool, int limit) {
    std::vector<Feasible> options;
    for (unsigned i = 0; i < pool.entries.size(); ++i) {
        auto value = model.minimum(pool.entries[i].letters,limit).changes;
        if (value <= limit) options.push_back({i,value});
    }
    return options;
}

inline void compare(Hits& hits, std::string x, std::string y, Pool const& a, Pool const& b,
                    std::optional<Change> c, Hits const* observed) {
    if (c) {
        if (c->index < x.size()) x.at(c->index) = c->sign;
        else y.at(c->index-x.size()) = c->sign;
    }
    edits::Model model(x,y);
    int limit = c ? 0 : 1;
    auto sx = allowed(model,a,limit);
    if (sx.empty()) return;
    auto sy = allowed(model,b,limit);
    for (auto [i,u] : sx) {
        for (auto [j,v] : sy) {
            if (u+v > limit) continue;
            auto groups = edits::combine(a.entries[i].letters,b.entries[j].letters);
            auto best = model.minimum(groups,limit);
            if (best.changes > limit) continue;
            auto pair = Pair{i,j};
            if (!c) {
                model.witness(groups,best);
                hits[pair] = Hit{best.changes == 0,true};
                continue;
            }
            auto before = observed->find(pair);
            if (before != observed->end() && before->second.exact) continue;
            auto& hit = hits[pair];
            if (!hit.at) model.witness(groups,best);
            hit.change(*c,x.size());
        }
    }
}

inline Hits analyze(std::string const& x, std::string const& y, Pool const& a, Pool const& b) {
    auto variants = neighbors(x+y);
    Hits original;
    compare(original,x,y,a,b,std::nullopt,nullptr);
    Hits result = original;
    #pragma omp parallel
    {
        Hits batch;
        #pragma omp for schedule(dynamic)
        for (unsigned i = 0; i < variants.size(); ++i)
            compare(batch,x,y,a,b,variants[i],&original);
        #pragma omp critical
        for (auto const& [key,value] : batch) result[key].append(value);
    }
    return result;
}

struct Tally {
    size_t exact{}, spell{}, signs{}, either{}, observed{}, x{}, y{}, shared{};

    void record(Hit const& v) {
        exact += v.exact;
        spell += v.spelling;
        signs += v.exact || v.at;
        either += v.spelling || v.at;
        observed += v.exact || v.existing;
        x += v.exact || v.left;
        y += v.exact || v.right;
        shared += v.spelling && (v.exact || v.at);
    }
};

struct Result {
    std::map<unsigned,Hit> left, right;
    Tally pairs;

    void include(Pair p, Hit const& h) {
        pairs.record(h);
        left[p.first].append(h);
        right[p.second].append(h);
    }

    static Tally distinct(std::map<unsigned,Hit> const& data) {
        Tally result;
        for (auto const& [id,h] : data) result.record(h);
        return result;
    }
};

}
