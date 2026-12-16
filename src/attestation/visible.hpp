#pragma once

#include "../language.hpp"
#include "cover.hpp"
#include <algorithm>
#include <map>
#include <numeric>
#include <set>
#include <tuple>

namespace attestation::visible {
using View = std::string_view;
using Guesses = std::array<char,3>;
using Scores = std::array<double,3>;
inline constexpr size_t width = 13;
inline constexpr size_t cube = 26*26*26;

struct Puzzle {
    std::string text;
    std::array<unsigned,width> source{};
    std::array<unsigned,3> counts{};
    std::string order;
    std::string known;
    std::string unknown;

    Puzzle(View signs, View mask):text(mask) {
        if (mask.size()!=width || signs.size()!=width) throw std::invalid_argument("Bad width");
        std::map<char,char> assignments;
        for (size_t i = 0; i < width; ++i) {
            char s = signs[i], c = text[i];
            auto [it,created] = assignments.emplace(s,c);
            if (it->second != c || (c!='?' && (c<'A' || c>'Z')))
                throw std::invalid_argument("Conflicting mask");
            if (created) {
                if (c=='?') unknown+=s;
                else {
                    order+=s;
                    known+=c;
                }
            }
        }
        if (unknown.size()!=3 || known.size()<5) throw std::invalid_argument("Expected three holes and at least five pins");
        for (size_t i=0; i<width; ++i) {
            auto j=unknown.find(signs[i]);
            if (j!=View::npos) {
                ++counts[j];
                source[i]=j;
            } else source[i]=3+order.find(signs[i]);
        }
        auto sorted=counts;
        std::ranges::sort(sorted);
        if (sorted!=std::array<unsigned,3>{1,2,3}) throw std::invalid_argument("Expected one, two and three occurrences");
    }

    std::string fill(View visible, Guesses const& values) const {
        std::string x(width,' ');
        for (size_t i=0; i<width; ++i) {
            auto j=source[i];
            x[i]=j<3 ? values[j] : visible[j-3];
        }
        return x;
    }

    template<class F>
    void enumerate(View visible, F&& accept) const {
        if (visible.size()!=known.size()) throw std::invalid_argument("Changed fixed length");
        Guesses cells;
        for (cells[0]='A'; cells[0]<='Z'; ++cells[0])
            for (cells[1]='A'; cells[1]<='Z'; ++cells[1])
                for (cells[2]='A'; cells[2]<='Z'; ++cells[2])
                    accept(fill(visible,cells));
    }

    std::vector<std::string> alternatives() const {
        std::string x=known;
        auto last=x.begin()+5;
        std::sort(x.begin(),last);
        std::vector<std::string> v;
        do v.push_back(x); while (std::next_permutation(x.begin(),last));
        return v;
    }
};

inline std::vector<Puzzle> selections(View signs,View truth) {
    if (signs.size()!=width || truth.size()!=width) throw std::invalid_argument("Malformed interval");
    std::array<std::set<char>,3> groups;
    for (char c : signs) {
        size_t n=std::ranges::count(signs,c);
        if (n<=3) groups[n-1].insert(c);
    }
    std::vector<Puzzle> cases;
    for (char a : groups[0]) for (char b : groups[1]) for (char c : groups[2]) {
        std::string m(truth);
        for (size_t j=0; j<width; ++j)
            if (signs[j]==a || signs[j]==b || signs[j]==c) m[j]='?';
        cases.emplace_back(signs,m);
    }
    return cases;
}

struct Weight {
    int edits;
    double cost;
    auto operator<=>(Weight const&) const = default;
};

struct Order {
    size_t lower=0, ties=0, admitted=0, literal=0;
    Weight current {3,infinity};
    std::string winner;

    void include(Weight score, Weight answer, View text) {
        admitted+=score.edits<2;
        literal+=score.edits==0;
        lower+=score<answer;
        ties+=score==answer;
        if (score<current || (score==current && text<winner)) {
            current=score;
            winner=text;
        }
    }
};

inline Scores weight(language::Mixture const& model, View text) {
    Scores result{1,1,1};
    for (size_t i=0; i<text.size(); ++i) {
        auto context=text.substr(0,i);
        auto c=text[i];
        double en=model.english.probability(context,c);
        double au=0.75*en+0.25*model.author.probability(context,c);
        double pe=0.90*au+0.10*model.peer.probability(context,c);
        result[0]*=en;
        result[1]*=au;
        result[2]*=pe;
    }
    return result;
}

using Weights=std::array<Weight,7>;

inline Weights evaluate(language::Mixture const& model, Dictionary const& dict, View text) {
    Weights out{};
    if (text.empty()) {
        out.fill({3,infinity});
        return out;
    }
    Analysis a(dict,text);
    size_t i=0;
    for (size_t k : {0,2}) for (bool b : {false,true}) {
        auto r=a.best(k,b);
        out[i++]={r.edits,r.cost};
    }
    for (auto p : weight(model,text)) out[i++]={0,-p};
    return out;
}

struct Result {
    Scores mass{};
    std::array<Order,7> ranks;
    Weights answer;
    size_t trials=0;
    std::array<size_t,3> tail{};
};

inline Result evaluateCase(Puzzle const& q, language::Mixture const& model, Dictionary const& dict, View trueText) {
    Result result;
    result.answer=evaluate(model,dict,trueText);
    q.enumerate(q.known,[&](View text){
        auto costs=evaluate(model,dict,text);
        for (size_t i=0;i<costs.size();++i) result.ranks[i].include(costs[i],result.answer[i],text);
        for (size_t k=0;k<3;++k) result.mass[k]-=costs[4+k].cost;
    });
    for (auto& names:q.alternatives()) {
        ++result.trials;
        Scores mass{};
        if (names==q.known) mass=result.mass;
        else q.enumerate(names,[&](View text){
            auto scores=weight(model,text);
            for (size_t k=0;k<3;++k) mass[k]+=scores[k];
        });
        for (size_t k=0;k<3;++k) result.tail[k]+=mass[k]>=result.mass[k];
    }
    return result;
}
}
