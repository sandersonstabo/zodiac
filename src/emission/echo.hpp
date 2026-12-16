#pragma once

#include "trial.hpp"
#include <tuple>
#include <unordered_set>

namespace emission::echo {

enum class Source {invented,observed,layout};

struct Match {
    Pair pair;
    Source source;
    unsigned base;
    bool reverse;
    unsigned offset;
    unsigned candidates;

    std::string label() const {
        switch (source) {
            case Source::invented: return "invented";
            case Source::observed: return "observed";
            case Source::layout: return "layout";
        }
        throw std::invalid_argument("Unknown type");
    }

    unsigned index(unsigned j) const {
        return base+(reverse?3-j:j);
    }

    std::string shortText(bool repeated) const {
        auto result=pair.x;
        if (repeated!=(source!=Source::invented)) std::swap(result.at(index(0)),result.at(index(1)));
        return result;
    }

    std::string word() const {
        return shortText(true).substr(base+!reverse,3);
    }

    bool supported(Counts const& counts) const {
        return source==Source::layout || trial::Case{pair,trial::Tier::other,true}.possible(counts);
    }
};

inline unsigned distinct(std::string_view s) {
    return std::unordered_set<char>(s.begin(),s.end()).size();
}

struct Partner {
    unsigned start,signs,offset;
    auto priority(std::string const& x,std::string const& y) const {
        return std::tuple{std::abs(int(trial::common(x,y).size())-5),
                          std::abs(int(signs)-29),std::abs(int(offset)-7),start};
    }
};

inline std::vector<Match> solved(std::string const& code) {
    auto reading=read_solution(code);
    std::vector<Fragment> longWindows;
    std::vector<unsigned> distinctCounts;
    for (unsigned j=0;j+32<=reading.size();++j) {
        longWindows.push_back(reading.window(j,32));
        distinctCounts.push_back(distinct(longWindows.back().cipher));
    }
    std::vector<Match> matches;
    for (unsigned i=0;i+13<=reading.size();++i) {
        auto a=reading.window(i,13);
        auto x=trial::simplify(a);
        for (unsigned base=0;base<10;++base) {
            if (distinct(x.substr(base,4))!=4) continue;
            for (bool reverse:{false,true}) for (auto type:{Source::invented,Source::observed}) {
                Match m{{code,x,"",a.literal,"",i+1,0},type,base,reverse,0,0};
                auto word=m.word();
                auto privateSign=m.shortText(true).at(m.index(0));
                auto best=std::tuple<int,int,int,unsigned>{};
                for (unsigned j=0;j<longWindows.size();++j) {
                    if (i<j+32 && j<i+13) continue;
                    auto const& y=longWindows[j].cipher;
                    if (y.find(privateSign)!=y.npos) continue;
                    auto k=y.find(word);
                    if (k==y.npos) continue;
                    Partner candidate{j,distinctCounts[j],unsigned(k)};
                    auto score=candidate.priority(x,y);
                    if (!m.candidates || score<best) {
                        best=score;
                        m.pair.y=y;
                        m.pair.second=longWindows[j].literal;
                        m.pair.finish=j+1;
                        m.offset=k;
                    }
                    ++m.candidates;
                }
                if (m.candidates) matches.push_back(m);
            }
        }
    }
    return matches;
}

inline std::vector<Match> layouts() {
    auto input=examples("target",1).at(0);
    std::string slots="000KMNN";
    std::vector<Match> result;
    do {
        auto x=input.x;
        unsigned at=0;
        for (unsigned j:{2,4,5,6,7,8,9}) x[j]=slots[at++];
        x[10]='[';
        result.push_back({{"layout",x,input.y,"","",unsigned(result.size()+1),0},Source::layout,9,false,7,1});
    } while (std::next_permutation(slots.begin(),slots.end()));
    return result;
}

}
