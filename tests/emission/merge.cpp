#include "../../src/emission/merge.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

double exact(Spec const& s,linkage::Model const& p,std::string const& x,std::string const& y,
             routes::Order const& row,routes::Order const& column) {
    auto names=Observation(x,y).labels;
    Kernel k(p,s.capacity);
    Wheels w(s.error);
    double total=0;
    for (unsigned key=0;key<(1u<<names.size());++key) {
        Counts use{};
        for (unsigned j=0;j<names.size();++j) ++use[key>>j&1];
        if (use[0]>s.capacity[0] || use[1]>s.capacity[1]) continue;
        double prior=1;
        std::vector<std::pair<std::string,std::string>> messages;
        auto encode=[&](std::string const& raw,routes::Order const& order){
            auto text=in_order(raw,order);
            State priorState(w,s.capacity,2);
            for (unsigned i=0;i<text.size();++i) {
                unsigned c=key>>names.find(text[i])&1;
                prior*=k.row(priorState,i)[c];
                priorState.context=(priorState.context*2+c)%k.modulus;
            }
            if (s.method==Operation::page || s.method==Operation::insertion) text=raw;
            auto cipher=text;
            for (auto& a:text) a='A'+(key>>names.find(a)&1);
            messages.emplace_back(cipher,text);
        };
        encode(x,row);
        encode(y,column);
        total+=prior*std::exp(logScore(profiles(messages,s.capacity),s.error));
    }
    return total;
}

void compare(Spec const& spec) {
    linkage::Model p(2,2);
    p.probabilities[1]={.55,.45};
    p.probabilities[2]={.32,.68,.57,.43};
    p.validate();
    std::string x="QFXARQWB",y="AQRBBFZ",common="QFARB";
    auto row=routes::stride(8,3),column=routes::stride(7,2);
    auto full=exact(spec,p,x,y,row,column),positive=full;
    for (char c:std::string("XW")) positive+=exact(spec,p,x,y.substr(0,6)+c,row,column);
    auto target=full*permutations(8,7)/permutations(2,2);
    auto required=positive*permutations(8,5);
    Merger merge(p,spec,2048,3);
    Single left(x,row,common),right(y,column,common);
    double estimate=0,anchors=0;
    for (int i=0;i<24;++i) {
        auto got=merge.run(left,right,373537+i);
        estimate+=got.exact/24;
        anchors+=got.positive/24;
    }
    std::cout<<estimate/target<<' '<<anchors/required<<std::endl;
    assert(std::abs(estimate/target-1)<.05 && std::abs(anchors/required-1)<.05);
}

int main() {
    for (unsigned m=1;m<=7;++m) for (unsigned x=0;x<(1u<<m);++x) for (unsigned y=0;y<(1u<<m);++y) {
        unsigned sum=0;
        for (unsigned step=0;step<m;++step) {
            bool overlap=false;
            for (unsigned i=0;i<m;++i) if ((x>>i&1) && (y>>((i+step)%m)&1)) overlap=true;
            sum+=!overlap;
        }
        assert(available(m,x,y)==sum);
    }
    compare({"reading",{3,5},.33,Operation::reading});
    compare({"permuted",{3,5},.66,Operation::page});
    compare({"inserted",{3,5},.33,Operation::insertion});
    compare({"integrated",{3,5},1,Operation::integrated});
    compare({"uniform",{3,5},1,Operation::reading});
    std::cout<<"Exact positions and all compatible toy keys checked\n";
}
