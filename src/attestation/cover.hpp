#pragma once

#include "readings.hpp"
#include <algorithm>
#include <cmath>
#include <limits>

namespace attestation {
inline constexpr size_t kinds = 3;
using Prices = std::array<double,kinds>;
inline constexpr double infinity = std::numeric_limits<double>::infinity();
inline constexpr Prices none{infinity,infinity,infinity};
inline constexpr std::array<std::string_view,kinds> vocabularies{"early","english","union"};

struct Node {
    std::array<uint32_t,26> child{};
    Mask branches = 0;
    uint32_t term = 0;
};

struct Term {
    std::string value;
    Prices price;
    size_t small() const { return !value.empty() && value.size() <= 2; }
};

class Dictionary {
    std::vector<Node> tree{Node{}};
    std::vector<Term> words{Term{"",{}}};

public:
    void add(std::string_view word, Prices price) {
        if (word.empty()) throw std::invalid_argument("Empty word");
        uint32_t node = 0;
        for (char c : word) {
            if (c < 'A' || c > 'Z') throw std::invalid_argument("Bad token");
            if (!tree[node].child[c-'A']) {
                tree[node].child[c-'A'] = tree.size();
                tree[node].branches |= letter(c);
                tree.emplace_back();
            }
            node = tree[node].child[c-'A'];
        }
        if (tree[node].term) throw std::invalid_argument("Duplicate token");
        tree[node].term = words.size();
        words.push_back({std::string(word),price});
    }

    uint32_t next(uint32_t node, char c) const { return tree[node].child[c-'A']; }
    uint32_t terminal(uint32_t node) const { return tree[node].term; }
    Mask following(uint32_t node) const { return tree[node].branches; }
    Term const& word(uint32_t id) const { return words[id]; }
};

struct Step {
    double cost = infinity;
    uint32_t first = 0;
    uint32_t second = 0;
    uint8_t source = 0;
    uint8_t prior = 0;
};

struct Rating {
    double cost = infinity;
    uint8_t edits = 2;
    uint8_t state = 0;

    bool allowed() const { return edits <= 1; }
};

class Analysis {
    Dictionary const& dict;
    std::string_view text;
    std::array<std::array<Step,6*kinds>,14> paths{};
    std::array<uint32_t,14> available{};

    void extend(size_t from, size_t to, bool edit, uint32_t first, uint32_t second) {
        auto const& a = dict.word(first);
        auto const& b = dict.word(second);
        auto small = a.small() + b.small();
        auto prior = available[from] & (edit ? (1u << (3*kinds))-1 : ~0u);
        for (; prior; prior &= prior-1) {
            size_t s = std::countr_zero(prior);
            auto k = s/3 % kinds;
            auto cost = paths[from][s].cost + a.price[k] + b.price[k];
            auto toIndex = (s - s%3) + std::min(size_t(2),s%3+small) + edit*3*kinds;
            auto& best = paths[to][toIndex];
            if (cost < best.cost) {
                best = {cost,first,second,uint8_t(from),uint8_t(s)};
                available[to] |= 1u << toIndex;
            }
        }
    }

    void finish(size_t from, size_t i, uint32_t node, uint32_t before = 0) {
        while (true) {
            if (auto t = dict.terminal(node); t && i > from)
                extend(from,i,true,before ? before : t,before ? t : 0);
            if (i == text.size()) return;
            node = dict.next(node,text[i++]);
            if (!node) return;
        }
    }

    void changes(size_t from, size_t i, uint32_t node) {
        if (i < text.size()) finish(from,i+1,node);
        eachLetter(dict.following(node),[&](char c) {
            auto u = dict.next(node,c);
            finish(from,i,u);
            if (i < text.size() && c != text[i]) finish(from,i+1,u);
        });
        if (i+1 >= text.size() || text[i] == text[i+1]) return;
        if (auto u = dict.next(node,text[i+1])) {
            if (auto v = dict.next(u,text[i])) finish(from,i+2,v);
            if (auto w = dict.terminal(u))
                if (auto v = dict.next(0,text[i])) finish(from,i+2,v,w);
        }
    }

public:
    Analysis(Dictionary const& lexicon, std::string_view x):dict(lexicon),text(x) {
        if (x.empty() || x.size() > 13 || !std::ranges::all_of(x,[](char c){ return c >= 'A' && c <= 'Z'; }))
            throw std::invalid_argument("Expected one through thirteen letters");
        for (size_t k = 0; k < kinds; ++k) {
            paths[0][3*k].cost = 0;
            available[0] |= 1u << (3*k);
        }
        for (size_t from = 0; from < x.size(); ++from) {
            auto mask = available[from];
            if (!mask) continue;
            uint32_t node = 0;
            for (size_t i = from; ; ++i) {
                if (auto t = dict.terminal(node)) extend(from,i,false,t,0);
                if (mask & ((1u << (3*kinds))-1)) changes(from,i,node);
                if (i == x.size()) break;
                node = dict.next(node,x[i]);
                if (!node) break;
            }
        }
    }

    Rating best(size_t k, bool limit) const {
        Rating result;
        for (uint8_t edits : {0,1}) {
            for (size_t small = 0; small < (limit ? 2u : 3u); ++small) {
                auto s = 3*(k+edits*kinds)+small;
                auto cost = paths[text.size()][s].cost;
                if (cost < result.cost) result = {cost,edits,uint8_t(s)};
            }
            if (result.allowed()) break;
        }
        return result;
    }

    std::string split(Rating r) const {
        if (!r.allowed()) return "-";
        std::string s;
        size_t i = text.size();
        while (i > 0) {
            auto const& t = paths[i][r.state];
            if (!t.first || t.source >= i) throw std::logic_error("Unreachable break");
            if (!s.empty()) s.insert(0," ");
            if (t.second) s.insert(0,dict.word(t.second).value+" ");
            s.insert(0,dict.word(t.first).value);
            r.state = t.prior;
            i = t.source;
        }
        return s;
    }
};
}
