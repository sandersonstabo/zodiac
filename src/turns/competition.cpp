#include "../fills/sequence.hpp"
#include "catalog.hpp"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <memory>

namespace turns {
using namespace phrasing;
constexpr std::string_view rules[3]={"separate","adjacent","prompted"};

struct Tally {
    uint64_t count{},better{},ties{},bestText{};
    long double sum{},tail{};
    double best{};

    void include(double p,double reference,uint64_t code) {
        ++count;
        better+=p>reference;
        ties+=p==reference;
        sum+=p;
        if (p<=reference) tail+=p;
        if (p>best) {
            best=p;
            bestText=code;
        }
    }

    void combine(Tally const& r) {
        count+=r.count;
        better+=r.better;
        ties+=r.ties;
        sum+=r.sum;
        tail+=r.tail;
        if (r.best>best || (r.best==best && r.bestText<bestText)) {
            best=r.best;
            bestText=r.bestText;
        }
    }
};

std::string display(Chain const& chain,Block block,std::string text,unsigned context) {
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

Tally unrestricted(std::vector<Mass> const& left,std::vector<Mass> const& right,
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

void assess(std::vector<Thresholds> const& records,Text const& vocab,double share) {
    Chain chain(vocab,share);
    auto reference=number("IAMONLY");
    auto baseline=std::lower_bound(records.begin(),records.end(),reference,
        [](Thresholds const& t,uint64_t n){return t.text<n;});
    if (baseline==records.end() || baseline->text!=reference)
        throw std::logic_error("Missing candidate");
    Block first{shortId("IS"),shortId("NOT"),true};
    Block second{shortId("NOT"),shortId("MAN"),false};
    std::vector<Mass> x(firstSize),y(secondSize);
    #pragma omp parallel for
    for (size_t i=0;i<x.size();++i) x[i]=sum(chain,first,letters(i,3));
    #pragma omp parallel for
    for (size_t i=0;i<y.size();++i) y[i]=sum(chain,second,letters(i,4));
    for (unsigned k=0;k<3;++k) {
        const double ref=x[reference/secondSize][k]*y[reference%secondSize][k];
        auto all=unrestricted(x,y,k,ref);
        Tally data[2][3][7]{};
        for (auto const& v:records) {
            double p=x[v.text/secondSize][k]*y[v.text%secondSize][k];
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
                    write(t,c?"fixed":"movable",e,s==6?-1:static_cast<int>(s),baseline->cost[c][e]<=s);
                }
            }
    }
}
}

int main(int argc,char** argv) {
    using namespace turns;
    if (argc!=3) throw std::invalid_argument("Expected PG-19 tokens and writer documents");
    auto x=read_pattern("z13").symbols;
    auto table=std::make_unique<Plane>(x,read_pattern("z32").symbols);
    auto records=merge(catalog(*table,x));
    std::cerr<<records.size()<<" distinct texts\n";
    phrasing::Text data;
    data.read(argv[1],false);
    data.read(argv[2],true);
    for (char c='A';c<='Z';++c) data.append(std::string(1,c),false);
    std::cout<<std::setprecision(15)<<"language\tcontext\tanchor\terrors\tskips\ttexts\teligible\tbetter\tties\tmass\ttail\tbest_fraction\tref_fraction\tbest\treading\n";
    for (double m:{0.,.25}) assess(records,data,m);
}
