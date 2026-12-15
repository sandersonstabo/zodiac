#pragma once

#include "counts.hpp"

namespace spacing {
class Store {
    Corpus const& source;
    std::array<std::unordered_map<std::string,Hits>,4> cached;
    std::array<Number,maximum+1> scales;

public:
    explicit Store(Corpus const& corpus): source(corpus) {
        scales[1] = 1;
        for (size_t i = 2; i <= maximum; ++i) scales[i] = scales[i-1]*source.tokens;
    }

    Index const& index(Part p, size_t length) const { return source.index(p,length); }
    Number const& factor(size_t n) const { return scales.at(n); }

    Hits query(Part p, std::string_view key) {
        auto& entries = cached[size_t(p)];
        std::string text(key);
        auto item = entries.find(text);
        if (item != entries.end()) return item->second;
        if (entries.size() >= 120000) entries.clear();
        auto hits = index(p,key.size()).lookup(key);
        entries.emplace(std::move(text),hits);
        return hits;
    }
};

class Window {
    struct Cell {
        Hits mask;
        size_t hidden;
    };
    Store& store;
    std::string pattern;
    size_t n;
    std::vector<Cell> spans;
    Paths final;

    Cell& span(size_t i, size_t j) { return spans[i*n+j-1]; }

    Paths build() {
        std::vector<Paths> rows(n+1);
        rows[n].total.literal = 1;
        rows[n].literal.count = 1;
        for (size_t i = n; i-- > 0;) {
            size_t hidden = 0;
            for (size_t j = i+1; j <= n; ++j) {
                hidden += pattern[j-1] == '.';
                auto p = part(i,j,n);
                auto key = std::string_view(pattern).substr(i,j-i);
                auto& cell = span(i,j);
                cell = {store.query(p,key),hidden};
                if (cell.mask.equal || cell.mask.different)
                    rows[i].offer(store.index(p,j-i),cell.mask,store.factor(j-i),key,rows[j]);
            }
        }
        return std::move(rows.front());
    }

public:
    Window(Store& memory, std::string_view mask) : store(memory), pattern(mask), n(mask.size()) {
        if (!n || n > maximum || !std::ranges::all_of(pattern,[](char x){ return x=='.' || capital(x); }))
            throw std::invalid_argument("Invalid mask");
        spans.resize(n*n);
        final = build();
    }

    Weight k() const { return 25*n; }
    size_t gaps() const { return spans[n-1].hidden; }
    Paths const& paths() const { return final; }
    Number noisyMass() const { return final.total.score(k()+25*gaps()); }

    Split inspect(std::string_view text) {
        if (text.size() != n || !std::ranges::all_of(text,capital))
            throw std::invalid_argument("Invalid proposed reading");
        for (size_t i = 0; i < n; ++i)
            if (pattern[i] != '.' && text[i] != pattern[i]) throw std::invalid_argument("Changed observation");
        std::vector<Split> rows(n+1);
        rows[n].chosen.literal = 1;
        for (size_t i = n; i-- > 0;) {
            for (size_t j = i+1; j <= n; ++j) {
                auto const& cell = span(i,j);
                if (!cell.mask.equal && !cell.mask.different) continue;
                auto p = part(i,j,n);
                auto key = text.substr(i,j-i);
                auto observed = cell.hidden ? store.query(p,key) : cell.mask;
                auto const& scale = store.factor(j-i);
                Counts real{scale*observed.equal,scale*observed.different};
                auto other = rivals(store.index(p,j-i),cell.mask,key,cell.hidden,k(),scale);
                rows[i].add(attach({std::move(real),std::move(other)},rows[j],k()));
            }
        }
        return std::move(rows.front());
    }
};
}
