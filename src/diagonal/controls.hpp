#pragma once

#include "shape.hpp"
#include <map>

namespace diagonal {
constexpr std::array measures={"fixed","projection","both","native","weave","printed"};
using Histogram=std::array<std::array<unsigned,33>,12>;

struct Comparison {
    std::map<std::string,Histogram> rows;
    void add(std::string const& name,Measurements const& values) {
        auto& row=rows[name];
        for (size_t i=0;i<values.size();++i) {
            ++row[2*i][values[i].linear];
            ++row[2*i+1][values[i].circular];
        }
    }
    void report(std::ostream& os) const {
        os<<"sample\tmethod\tview\tsize\tat_most_six";
        for (unsigned j=5;j<=32;++j) os<<'\t'<<j;
        os<<'\n';
        for (auto const& [name,row]:rows) for (size_t j=0;j<row.size();++j) {
            auto const& counts=row[j];
            os<<name<<'\t'<<measures[j/2]<<'\t'<<(j%2?"circle":"line")<<'\t'
              <<std::accumulate(counts.begin(),counts.end(),0u)<<'\t'<<counts[5]+counts[6];
            for (unsigned k=5;k<=32;++k) os<<'\t'<<counts[k];
            os<<'\n';
        }
    }
};

template<class F>
void subsets(std::vector<unsigned> const& all,F const& visit) {
    for (size_t i=0;i<all.size();++i)
        for (size_t j=0;j<i;++j)
            for (size_t k=0;k<j;++k)
                for (size_t a=0;a<k;++a)
                    for (size_t b=0;b<a;++b) visit(Sites{all[b],all[a],all[k],all[j],all[i]});
}

inline void classify(Comparison& out,std::string_view y,std::vector<Test> const& options) {
    std::vector<unsigned> singles;
    for (unsigned i=0;i<y.size();++i) if (std::ranges::count(y,y[i])==1) singles.push_back(i);
    subsets(singles,[&](Sites const& sites){
        auto best=measure(options,sites);
        out.add("singletons",best);
        unsigned upper=0,capitals=0,marks=0,actual=0;
        for (auto i:sites) {
            upper+=i<17;
            capitals+=uppercase(y[i]);
            marks+=y[i]=='[' || y[i]=='z';
            actual+=shared.find(y[i])!=shared.npos;
        }
        bool clustered=rowLength(sites,false)<=3 && rowLength(sites,true)<=3;
        if (actual==5) out.add("actual",best);
        if (upper==3) {
            out.add("split",best);
            if (clustered) out.add("compact",best);
        }
        if (capitals!=3 || marks!=2) return;
        out.add("marks",best);
        if (upper!=3) return;
        out.add("marks_split",best);
        if (clustered) out.add("marks_compact",best);
    });
}

inline unsigned price(std::string_view x,std::string_view y,std::string_view a,std::string_view b) {
    std::array<unsigned,128> high{};
    std::array<std::array<unsigned char,26>,128> freq{};
    unsigned extra=0;
    auto add=[&](std::string_view signs,std::string_view text) {
        for (unsigned i=0;i<signs.size();++i) {
            auto c=signs[i],letter=text[i];
            auto n=++freq[c][letter-'A'];
            if (n>high[c]) high[c]=n;
            else ++extra;
        }
    };
    add(x,a);
    add(y,b);
    return extra;
}

struct Sample {
    std::string name;
    Order first,second;
    std::array<unsigned,46> counts{};
    void add(std::string_view x,std::string_view y,std::string_view a,std::string_view b) {
        auto u=in_order(x,first),v=in_order(y,second);
        ++counts[price(u,v,a,b)];
    }
    void row(std::string_view code,std::ostream& os) const {
        uint64_t sum=0;
        for (unsigned j=0;j<counts.size();++j) sum+=j*counts[j];
        os<<code<<'\t'<<name<<'\t'<<std::accumulate(counts.begin(),counts.end(),0u)<<'\t'
          <<counts[0]<<'\t'<<counts[1]<<'\t'<<counts[2]<<'\t'<<sum<<'\n';
    }
};

inline void known(Comparison& out,std::vector<Test> const& options,std::string const& code,std::ostream& os) {
    auto rd=read_solution(code);
    auto full=rd.window(0,rd.size());
    std::string_view s=full.cipher,p=full.literal;
    auto x0=routes::stride(13,1),x2=routes::stride(13,2);
    auto y0=routes::stride(32,1),y2=routes::diagonal(2,17,15,0);
    std::vector<Sample> controls={{"printed",x0,y0},{"projected",projected(13,2),projected(32,2)},
        {"native",x2,y2},{"short",x2,y0},{"long",x0,y2},{"alternative",x0,routes::diagonal(2,17,15,0,14)}};
    for (unsigned i=0;i+13<=s.size();++i) for (unsigned j=0;j+32<=s.size();++j) {
        if (j<i+13 && i<j+32) continue;
        auto x=s.substr(i,13),y=s.substr(j,32);
        std::array<bool,128> seen{};
        Sites sites{};
        unsigned n=0;
        bool one=true;
        for (unsigned t=0;t<y.size();++t) {
            char c=y[t];
            if (x.find(c)==x.npos) continue;
            if (seen[c]) one=false;
            else {
                seen[c]=true;
                if (n<5) sites[n]=t;
                if (++n>5) break;
            }
        }
        if (n!=5) continue;
        for (auto& trial:controls) trial.add(x,y,p.substr(i,13),p.substr(j,32));
        if (one) out.add(code,measure(options,sites));
    }
    for (auto const& trial:controls) trial.row(code,os);
}

inline void analyze(std::string_view y,std::string const& directory) {
    std::ofstream route(directory+"orders.tsv"),comp(directory+"cluster.tsv"),control(directory+"solved.tsv");
    auto options=orders();
    Sites sites{};
    for (unsigned i=0;i<shared.size();++i) sites[i]=y.find(shared[i]);
    route<<"family\tstep\tlinear\tcircular\tA\tE\tM\thook\tcrosshair\ttext\n";
    for (auto const& rule:options) {
        auto s=span(sites,rule.rank);
        route<<rule.family<<'\t'<<rule.step<<'\t'<<s.linear<<'\t'<<s.circular;
        for (auto i:sites) route<<'\t'<<rule.rank[i]+1;
        route<<'\t'<<in_order(y,rule.order)<<'\n';
    }
    Comparison data;
    classify(data,y,options);
    control<<"cipher\tmethod\tpairs\texact\tone\ttwo\tchanges\n";
    for (auto code:{"z408","z340"}) known(data,options,code,control);
    data.report(comp);
    comp.close();
    route.close();
    control.close();
    if (!comp || !route || !control) throw std::runtime_error("Writing control tables failed");
}
}
