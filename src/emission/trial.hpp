#pragma once

#include "panel.hpp"
#include "restriction.hpp"
#include "capacity.hpp"

namespace emission::trial {
using Pattern=std::vector<unsigned>;

inline Pattern profile(std::string_view message,std::string_view names) {
    Pattern counts;
    for (auto c:names) counts.push_back(std::count(message.begin(),message.end(),c));
    std::sort(counts.begin(),counts.end());
    return counts;
}

inline std::string simplify(Fragment const& f) {
    std::string result;
    for (auto c:f.literal) result+=f.cipher.at(f.literal.find(c));
    return result;
}

inline std::string common(std::string_view x,std::string_view y) {
    std::string result;
    for (auto c:x) if (y.find(c)!=y.npos && result.find(c)==result.npos) result+=c;
    return result;
}

inline std::string shift(std::string y,std::string_view links,unsigned step) {
    for (auto& c:y) {
        auto k=links.find(c);
        if (k!=links.npos) c=links[(k+step)%links.size()];
    }
    return y;
}

class Exchange {
    std::array<unsigned,5> source;
    explicit Exchange(std::array<unsigned,5> p):source(p) {}
public:
    static std::vector<Exchange> alternatives() {
        std::array<unsigned,5> p{0,1,2,3,4};
        std::vector<Exchange> all{Exchange(p)};
        while (std::next_permutation(p.begin(),p.end())) {
            unsigned fixed=0;
            bool self=true;
            for (unsigned i=0;i<p.size();++i) {
                fixed+=p[i]==i;
                self&=p[p[i]]==i;
            }
            if (self && fixed==1) all.push_back(Exchange(p));
        }
        return all;
    }

    unsigned code() const {
        unsigned n=0;
        for (auto i:source) n=n*10+i+1;
        return n;
    }

    std::string apply(std::string y,std::string_view links) const {
        if (links.size()!=source.size()) throw std::invalid_argument("Expected five shared signs");
        for (auto& c:y) {
            auto i=links.find(c);
            if (i!=links.npos) c=links[source[i]];
        }
        return y;
    }
};

enum class Tier { exact, right, left, single, other };

inline Tier classify(std::string_view x,std::string_view y,std::string_view links) {
    if (links.size()!=5) throw std::invalid_argument("Five links required");
    if (profile(y,links)!=Pattern(5,1)) return Tier::other;
    bool left=profile(x,links)==Pattern{1,1,1,2,2};
    auto counts=profile(y,Observation(y,"").labels);
    bool right=counts.size()==29 && counts.back()==2;
    if (right) return left?Tier::exact:Tier::right;
    return left?Tier::left:Tier::single;
}

struct Case {
    Pair pair;
    Tier tier;
    bool primary;

    bool possible(Counts const& m) const {
        auto names=pair.reading().labels;
        auto plaintext=pair.first+pair.second,signs=pair.x+pair.y;
        Counts used{};
        for (auto sign:names) {
            unsigned letter=plaintext.at(signs.find(sign))-'A';
            if (++used.at(letter)>m.at(letter)) return false;
        }
        return true;
    }

    std::string links() const { return common(pair.x,pair.y); }

    Observation data(int rotation) const {
        return Observation(pair.x,rotation<0?"":shift(pair.y,links(),rotation));
    }
};

inline std::vector<Case> examples(std::string const& code) {
    auto message=read_solution(code);
    std::vector<Case> trials;
    auto all=message.window(0,message.size());
    std::string_view symbols=all.cipher;
    for (unsigned i=0;i+13<=message.size();++i) {
        auto a=message.window(i,13);
        auto x=simplify(a);
        if (profile(x,Observation(x,"").labels)!=Pattern{1,1,1,1,2,2,2,3}) continue;
        std::vector<unsigned> choices;
        Tier tier=Tier::other;
        for (unsigned j=0;j+32<=message.size();++j) {
            if (j<i+13 && i<j+32) continue;
            auto y=symbols.substr(j,32);
            auto links=common(x,y);
            if (links.size()!=5) continue;
            auto level=classify(x,y,links);
            if (level<tier) {
                tier=level;
                choices.clear();
            }
            if (level==tier) choices.push_back(j);
        }
        if (choices.empty()) throw std::invalid_argument("No partner in selected cipher");
        auto primary=choices[(choices.size()-1)/2];
        for (auto j:choices) {
            if (j!=primary && tier!=Tier::exact) continue;
            auto b=message.window(j,32);
            trials.push_back({{code,x,b.cipher,a.literal,b.literal,i+1,j+1},tier,j==primary});
        }
    }
    return trials;
}

using Letters=std::array<double,26>;
using Prediction=std::array<Letters,8>;

struct Half {
    double weight{};
    Prediction totals{};

    void add(Prediction const& p,double w) {
        weight+=w;
        for (unsigned j=0;j<8;++j)
            for (unsigned a=0;a<26;++a) totals[j][a]+=w*p[j][a];
    }

    Letters probabilities(unsigned j) const {
        if (!(weight>0)) throw std::logic_error("Empty half");
        Letters p=totals.at(j);
        for (auto& mass:p) mass/=weight;
        return p;
    }
};

struct Score {
    unsigned winner,first,second,rank;
    double truth,highest,cross,distance;
    static unsigned mode(Letters const& p) {
        return std::max_element(p.begin(),p.end())-p.begin();
    }
    Score(Letters const& p,Letters const& u,Letters const& v,unsigned t)
        : winner(mode(p)),first(mode(u)),second(mode(v)),rank(1),truth(p.at(t)),highest(p[winner]),
          cross(1-u[t]-v[t]),distance(0) {
        for (unsigned a=0;a<26;++a) {
            cross+=u[a]*v[a];
            distance+=.5*std::abs(u[a]-v[a]);
            rank+=p[a]>truth;
        }
    }
};

struct Evidence {
    Batches joint;
    Half halves[2],pooled;
    void add(Prediction const& prediction,double mass,unsigned split) {
        joint.add(mass);
        halves[split].add(prediction,mass);
        pooled.add(prediction,mass);
    }
    Score score(unsigned sign,char correct) const {
        return Score(pooled.probabilities(sign),halves[0].probabilities(sign),
                     halves[1].probabilities(sign),correct-'A');
    }
};

template<class Generate>
Evidence measure(unsigned blocks,uint64_t seed,Generate const& generate) {
    Evidence evidence;
    std::mt19937_64 generator(seed);
    for (unsigned block=0;block<blocks;++block) {
        Prediction estimate{};
        auto project=[&](State const& s,double weight) {
            for (unsigned j=0;j<8;++j) estimate[j][s.key[j]/width]+=weight;
        };
        auto out=generate(generator(),project);
        evidence.add(estimate,std::exp(out.pair),block%2);
    }
    return evidence;
}

inline Evidence recover(Kernel const& k,double error,Observation const& data,Population<Restricted>& particles,
                        unsigned blocks,uint64_t seed) {
    Restriction selected(k,error,1.);
    Wheels wheels(error);
    return measure(blocks,seed,[&](uint64_t state,auto const& project){
        return selected.run(particles,wheels,data,true,state,project);
    });
}

template<class Pool>
Evidence adapt(Kernel const& k,Pool& wheels,Observation const& data,Population<State>& particles,
               unsigned blocks,uint64_t seed) {
    return measure(blocks,seed,[&](uint64_t state,auto const& project){
        return constrained(k,wheels,particles,data,state,project);
    });
}
}
