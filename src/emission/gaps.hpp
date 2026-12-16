#pragma once

#include "trial.hpp"
#include <map>
#include <tuple>
#include <unordered_map>

namespace emission::gaps {
using Text = std::string;
using View = std::string_view;

inline unsigned distinct(View s) {
    std::array<bool,256> seen{};
    unsigned count = 0;
    for (unsigned char c : s) {
        count += !seen[c];
        seen[c] = true;
    }
    return count;
}

inline bool candidate(View x, View y, unsigned a, unsigned b) {
    if (a+5>x.size() || b+5>y.size()) return false;
    auto u=x.substr(a,5),v=y.substr(b,5);
    if (u[1]!=v[1] || u[3]!=v[3] || distinct(u)!=5 || distinct(v)!=5) return false;
    for (unsigned i : {0,2,4}) if (x.find(v[i])!=x.npos) return false;
    return true;
}

struct Site {
    Pair pair;
    unsigned a,b;
    unsigned candidates=1;
    Text left() const { return pair.first.empty() ? "" : pair.first.substr(a,5); }
    Text right() const { return pair.second.empty() ? "" : pair.second.substr(b,5); }
    auto priority() const {
        int shared=std::abs(int(trial::common(pair.x,pair.y).size())-5);
        int d=std::abs(int(distinct(pair.x))-8)+std::abs(int(distinct(pair.y))-29)+shared;
        return std::tuple{d,shared,a+std::abs(int(b)-25),pair.start,pair.finish};
    }
    bool possible(Counts const& capacity) const {
        return pair.first.empty() || trial::Case{pair,trial::Tier::other,true}.possible(capacity);
    }
};

inline std::vector<Site> known(Text const& code) {
    auto reading=read_solution(code);
    auto whole=reading.window(0,reading.size());
    std::map<std::pair<unsigned,unsigned>,Site> table;
    for (unsigned i=0;i+13<=reading.size();++i) {
        auto fragment=reading.window(i,13);
        auto x=trial::simplify(fragment);
        for (unsigned a=0;a<=8;++a) {
            for (unsigned offset=0;offset+5<=reading.size();++offset) {
                if (!candidate(x,whole.cipher,a,offset)) continue;
                for (unsigned j=offset>27 ? offset-27 : 0;j<=offset && j+32<=reading.size();++j) {
                    if (i<j+32 && j<i+13) continue;
                    auto y=reading.window(j,32);
                    Site value{{code,x,y.cipher,fragment.literal,y.literal,i+1,j+1},a,offset-j};
                    auto key=std::pair{i+a,offset};
                    auto [it,added]=table.try_emplace(key,value);
                    if (added) continue;
                    auto& best=it->second;
                    auto count=best.candidates+1;
                    if (value.priority()<best.priority()) best=std::move(value);
                    best.candidates=count;
                }
            }
        }
    }
    std::vector<Site> result;
    for (auto& [_,v]:table) result.push_back(std::move(v));
    return result;
}

constexpr unsigned missing=26*26*26*26*26;

inline unsigned encode(View word) {
    if (word.empty()) return missing;
    if (word.size()!=5) throw std::invalid_argument("Five letters required");
    unsigned k=0;
    for (char c:word) {
        if (c<'A' || c>'Z') throw std::invalid_argument("Invalid letter");
        k=k*26+c-'A';
    }
    return k;
}

inline Text decode(unsigned value) {
    if (value>=missing) throw std::invalid_argument("Invalid five-letter code");
    Text word(5,'A');
    for (unsigned i=5;i--;value/=26) word[i]+=value%26;
    return word;
}

constexpr std::array labels{"match","one","three","five","ofthe","onthe","inthe","any_of","any_common",
                           "truth_x","truth_y","truth_pair","x_of","y_of","x_common","y_common"};

struct Events {
    std::array<double,labels.size()> mass{};
    double log{};
    std::unordered_map<unsigned,double> winners;

    double weight(unsigned word) const {
        auto found=winners.find(word);
        return found==winners.end()?0.0:found->second;
    }

    void record(unsigned x,unsigned y,unsigned truthX,unsigned truthY,double p) {
        static const unsigned first=encode("OFTHE"),second=encode("ONTHE"),third=encode("INTHE");
        bool a=x==first || x==second || x==third;
        bool b=y==first || y==second || y==third;
        bool same=x==y;
        if (same) winners[x]+=p;
        constexpr unsigned sq=26*26;
        std::array flags{same,x/(sq*sq)==y/(sq*sq),(x/sq)%26==(y/sq)%26,x%26==y%26,
                         same && x==first,same && x==second,same && x==third,
                         x==first || y==first,a || b,x==truthX,y==truthY,x==truthX && y==truthY,
                         x==first,y==first,a,b};
        for (size_t i=0;i<mass.size();++i) if (flags[i]) mass[i]+=p;
    }

    void verify() const {
        double total=0;
        for (auto [_,part]:winners) total+=part;
        if (!std::isfinite(log) || std::abs(total-mass[0])>1.e-9 ||
            mass[0]>std::min({mass[1],mass[2],mass[3]})+1.e-9 ||
            std::abs(mass[12]+mass[13]-mass[4]-mass[7])>1.e-9 ||
            mass[11]>std::min(mass[9],mass[10])+1.e-9)
            throw std::logic_error("Inconsistent repeat totals");
    }
};

struct Project {
    std::array<unsigned,5> left,right;
    unsigned a,b;
    Project(Observation const& data,Site const& item) : a(encode(item.left())),b(encode(item.right())) {
        if (!candidate(item.pair.x,item.pair.y,item.a,item.b) || data.boundary!=13 || data.path.size()!=45)
            throw std::invalid_argument("Invalid five-cell window");
        for (unsigned i=0;i<5;++i) {
            left[i]=data.path[item.a+i].id;
            right[i]=data.path[13+item.b+i].id;
        }
    }
    void add(Events& dest,State const& s,double p) const {
        unsigned x=0,y=0;
        for (unsigned i=0;i<5;++i) {
            x=x*26+s.key[left[i]]/width;
            y=y*26+s.key[right[i]]/width;
        }
        dest.record(x,y,a,b,p);
    }
};

inline std::vector<unsigned> leading(std::vector<Events> const& sample,unsigned limit) {
    std::unordered_map<unsigned,double> total;
    for (auto const& s:sample)
        for (auto const& [w,p]:s.winners) total[w]+=p*std::exp(s.log);
    std::vector<unsigned> ids;
    for (auto [w,p]:total) if (p>0) ids.push_back(w);
    limit=std::min(limit,unsigned(ids.size()));
    std::partial_sort(ids.begin(),ids.begin()+limit,ids.end(),[&](unsigned a,unsigned b){
        return total.at(a)==total.at(b)?a<b:total.at(a)>total.at(b);
    });
    ids.resize(limit);
    return ids;
}
}
