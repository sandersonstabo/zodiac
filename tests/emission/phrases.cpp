#include "../../src/emission/phrases.hpp"

#include <cassert>
#include <random>

using namespace emission::phrases;

linkage::Model make_table(std::mt19937& rng,int span,bool tied) {
    linkage::Model model(5,span);
    for (auto& p:model.probabilities) {
        for (auto& x:p) x=tied?1:1+rng()%40;
        for (size_t i=0;i<p.size();i+=5) {
            double sum=std::accumulate(p.begin()+i,p.begin()+i+5,0.);
            for (unsigned j=0;j<5;++j) p[i+j]/=sum;
        }
    }
    model.validate();
    return model;
}

Score direct(linkage::Model const& model,View word) {
    Score out=0;
    for (size_t i=0;i<word.size();++i) {
        size_t len=std::min<size_t>(model.degree,i+1);
        unsigned code=0;
        for (char c:word.substr(i+1-len,len)) code=code*model.base+c-'A';
        out+=value(model.probabilities[len][code]);
    }
    return out;
}

void check(std::mt19937& rng,int span,bool tied,bool norm,unsigned n) {
    auto a=make_table(rng,span,tied),b=make_table(rng,span,tied);
    Bounds left(a),right(b);
    Best expected(n),actual(n);
    for (const Instance& q:std::vector<Instance>{
        {"AabDab","cBadeECdb","cBadeeECdb","12111","12231",0},
        {"Cacaa","bcadDdbE","bcadDdb","2111","02143",0},
        {"CAB","ACCBC","ACA","-","00000",0},
        {"baaBac","DBba","DBba","112","43211",0},
        {"ab","bca","bca","111","00001",0}}) {
        unsigned k=q.costs=="-"?0:q.costs.size();
        for (unsigned z=0;z<linkage::cells(5,k);++z) {
            auto id=z;
            std::string assigned=q.costs,available=q.stock;
            bool valid=true;
            std::array<bool,5> taken{};
            for (char c:q.shortText) if (c<'a') taken[c-'A']=true;
            for (unsigned i=0;i<k;++i) {
                auto letter=id%5;
                id/=5;
                if (q.shortText.find(char('a'+i))!=Text::npos) {
                    if (taken[letter]) valid=false;
                    taken[letter]=true;
                }
                available[letter]-=q.costs[i]-'0';
                if (available[letter]<'0') valid=false;
                assigned[i]=char('A'+letter);
            }
            if (!valid) continue;
            auto fill=[&assigned](Text t) {
                for (char& c:t) if (c>='a') c=assigned.at(c-'a');
                return t;
            };
            auto x=fill(q.shortText),y=fill(q.longText),s=norm?fill(q.canonical):y;
            auto sx=direct(a,x),sy=direct(b,s);
            expected.offer({Score(s.size())*sx+Score(y.size())*sy,sx,sy,x,y,s});
        }
        auto search=Search(q,left,right,norm,actual);
        search.run();
    }
    assert(expected.top==actual.top);
}

int main() {
    std::mt19937 rng(17837);
    for (int span=1;span<=5;++span)
        for (bool tied:{true,false}) for (bool norm:{true,false}) for (unsigned n:{1,8,80,20000})
            check(rng,span,tied,norm,n);
}
