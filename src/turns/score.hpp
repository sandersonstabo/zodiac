#pragma once

#include "../evidence.hpp"
#include <map>
#include <limits>

namespace turns {
struct Score {
    unsigned breaks{}, skips{};
    auto operator<=>(Score const&) const = default;
    Score& operator+=(Score rhs) {
        breaks += rhs.breaks;
        skips += rhs.skips;
        return *this;
    }
};

struct Choice {
    unsigned minimum;
    unsigned other;
    std::string order;
};

struct Result {
    Choice byBreak, bySkip;
    bool together() const { return byBreak.other==bySkip.minimum; }
};

inline Score evaluate(std::string_view order, std::vector<Transition> const& edges) {
    std::array<unsigned,128> position{};
    for (unsigned i = 0; i<order.size(); ++i) position[order[i]]=i;
    Score result;
    for (auto [a,b] : edges) {
        unsigned after = position[b]+(position[b]<=position[a]?order.size():0);
        unsigned skipped = after-position[a]-1;
        result += {skipped!=0,skipped};
    }
    return result;
}

inline Result solve(Cycle const& group) {
    auto order = group.signs;
    if (order.size()<=1 || evaluate(order,group.steps).breaks==0)
        return {{0,0,order},{0,0,order}};
    std::sort(order.begin(),order.end());
    constexpr auto high = std::numeric_limits<unsigned>::max();
    Result best{{high,high,{}},{high,high,{}}};
    do {
        auto [b,s] = evaluate(order,group.steps);
        if (std::tie(b,s)<std::tie(best.byBreak.minimum,best.byBreak.other)) best.byBreak={b,s,order};
        if (std::tie(s,b)<std::tie(best.bySkip.minimum,best.bySkip.other)) best.bySkip={s,b,order};
        if (!s) break;
    } while (std::next_permutation(order.begin()+1,order.end()));
    return best;
}

struct Measures {
    Score low;
    unsigned skipsAtBreaks{}, breaksAtSkips{}, affected{}, turns{};
    bool together() const { return skipsAtBreaks==low.skips; }

    explicit Measures(Observation const& o) {
        for (auto const& cycle : o.cycles) {
            if (cycle.signs.empty()) continue;
            auto q = solve(cycle);
            low += {q.byBreak.minimum,q.bySkip.minimum};
            skipsAtBreaks += q.byBreak.other;
            breaksAtSkips += q.bySkip.other;
            affected += q.byBreak.minimum>0;
            if (cycle.signs.size()>1) turns += cycle.steps.size();
        }
        if (std::min(3u,low.breaks)!=o.exceptions() || together()!=(breaksAtSkips==low.breaks))
            throw std::logic_error("Inconsistent turn costs");
    }
};

using Key = std::array<char,128>;

inline bool assign(Key& k, std::string_view s, std::string_view w) {
    if (s.size()!=w.size()) throw std::invalid_argument("Assignment length mismatch");
    for (unsigned i = 0; i<s.size(); ++i) {
        auto& q = k.at(s[i]);
        if (q && q!=w[i]) return false;
        q = w[i];
    }
    return true;
}

inline Observation projection(Key const& key, std::string_view x, std::string_view y) {
    Observation o;
    for (auto text : {x,y}) {
        std::string observed, letters;
        for (char c : text) if (key[c]) {
            observed += c;
            letters += key[c];
        }
        o.read(observed,letters);
    }
    return o;
}

inline Key fill(Key partial, std::string_view x, std::string_view y) {
    std::array<unsigned,128> count{};
    for (auto text : {x,y}) for (char c : text) ++count[c];
    std::string free;
    for (char a = 'A'; a<='Z'; ++a) if (std::ranges::find(partial,a)==partial.end()) free += a;
    unsigned next = 1;
    for (unsigned j = 0; j<count.size(); ++j)
        if (count[j] && !partial[j]) partial[j]=free.at(count[j]==1 ? 0 : next++);
    return partial;
}
}
