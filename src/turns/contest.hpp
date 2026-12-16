#pragma once

#include "weigh.hpp"

namespace turns {
inline std::string display(Chain const& chain,Block block,std::string text,unsigned context) {
    std::string choice;
    double best=0;
    enumerate(chain,block,text,[&](unsigned v,Mass m) {
        if (m[context]<=best) return;
        best=m[context];
        choice.clear();
        for (unsigned i=0;i<text.size();++i) {
            choice+=text[i];
            if ((v>>i)&1) choice+=' ';
        }
    });
    return choice;
}

inline Tally unrestricted(std::vector<Mass> const& left,std::vector<Mass> const& right,
                   unsigned context,double reference) {
    std::vector<double> weights;
    weights.reserve(right.size());
    for (auto const& r:right) weights.push_back(r[context]);
    std::sort(weights.begin(),weights.end());
    std::vector<long double> prefix(weights.size()+1);
    for (size_t i=0;i<weights.size();++i) prefix[i+1]=prefix[i]+weights[i];
    auto rBest=std::max_element(right.begin(),right.end(),[&](Mass const& a, Mass const& b) {
        return a[context]<b[context];
    })-right.begin();
    Tally t{};
    for (size_t i=0;i<left.size();++i) {
        double a=left[i][context];
        auto lo=std::lower_bound(weights.begin(),weights.end(),reference,[&](double w,double b){return a*w<b;});
        auto hi=std::upper_bound(lo,weights.end(),reference,[&](double b,double w){return b<a*w;});
        t.ties+=hi-lo;
        t.better+=weights.end()-hi;
        t.count+=weights.size();
        t.sum+=a*prefix.back();
        t.tail+=a*prefix[hi-weights.begin()];
        if (a*weights.back()>t.best) {
            t.best=a*weights.back();
            t.bestText=i*secondSize+rBest;
        }
    }
    return t;
}

inline void assess(std::vector<Thresholds> const& records,Text const& vocab,double share) {
    Chain chain(vocab,share);
    auto reference=number("IAMONLY");
    auto baseline=std::lower_bound(records.begin(),records.end(),reference,
        [](Thresholds const& t,uint64_t n){return t.text<n;});
    bool present=baseline!=records.end() && baseline->text==reference;
    Weights weights(chain);
    auto const& [first,second,x,y]=weights;
    for (unsigned k=0;k<3;++k) {
        const double ref=weights(reference,k);
        auto all=unrestricted(x,y,k,ref);
        Tally data[2][3][7]{};
        for (auto const& v:records) {
            double p=weights(v.text,k);
            for (unsigned c=0;c<2;++c)
                for (unsigned e=0;e<3;++e) {
                    auto cost=v.cost[c][e];
                    if (cost<7) data[c][e][cost].include(p,ref,v.text);
                }
        }
        auto write=[&](Tally const& t,std::string_view anchor,int e,int s,bool eligible) {
            std::cout<<(share?"writer":"books")<<'\t'<<rules[k]<<'\t'<<anchor<<'\t'<<e<<'\t'<<s
                     <<'\t'<<t.count<<'\t'<<eligible<<'\t'<<t.better<<'\t'<<t.ties<<'\t'<<t.sum/all.sum;
            if (t.count) {
                auto text=phrase(t.bestText);
                std::cout<<'\t'<<t.tail/t.sum<<'\t'<<t.best/t.sum<<'\t'<<(eligible?ref/t.sum:0)
                         <<'\t'<<text<<'\t'<<display(chain,first,text.substr(0,3),k)<<" NOT "
                         <<display(chain,second,text.substr(6,4),k)<<" MAN\n";
            } else std::cout<<"\t-\t-\t-\t-\t-\n";
        };
        write(all,"unrestricted",-1,-1,true);
        for (unsigned c=0;c<2;++c)
            for (unsigned e=0;e<3;++e) {
                Tally t;
                for (unsigned s=0;s<=6;++s) {
                    t.combine(data[c][e][s]);
                    write(t,c?"fixed":"movable",e,s==6?-1:static_cast<int>(s),present && baseline->cost[c][e]<=s);
                }
            }
    }
}

inline void contest(std::vector<Thresholds> const& records,char const* words,char const* writer) {
    phrasing::Text data;
    data.read(words,false);
    data.read(writer,true);
    for (char c='A';c<='Z';++c) data.append(std::string(1,c),false);
    std::cout<<std::setprecision(15)<<"language\tcontext\tanchor\terrors\tskips\ttexts\teligible\tbetter\tties\tmass\ttail\tbest_fraction\tref_fraction\tbest\treading\n";
    for (double m:{0.,.25}) assess(records,data,m);
}
}
