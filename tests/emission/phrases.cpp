#include "../../src/emission/breaks.hpp"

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

Score finish(linkage::Model const& model,View word) {
    size_t len=std::min<size_t>(word.size(),model.degree);
    unsigned code=0;
    for (char c:word.substr(word.size()-len)) code=code*model.base+c-'A';
    return value(model.probabilities[len][code]);
}

void segmented(std::mt19937& rng,int span,bool omit) {
    auto a=make_table(rng,span,false),b=make_table(rng,span,false);
    auto c=make_table(rng,2,false),d=make_table(rng,2,false);
    Bounds reset(a),start(b),finishAll(c),finishShort(d);
    Reading x(reset,start,&finishAll,&finishShort,1+4+32);
    Reading y(reset,start,&finishAll,&finishShort,4+8+128);
    if (omit) {
        x.omit=7;
        y.omit=240;
    }
    for (unsigned n:{1,8,98}) {
        Best actual(n),expected(n);
        Instance q{"aEbac","bcBABDaAc","bcBABDaAc","111","32121",0};
        Search(q,x,y,false,actual).run();
        for (char i='A';i<'E';++i) for (char j='A';j<'E';++j) for (char k='A';k<'E';++k) {
            if (i==j || i==k || j==k) continue;
            Text t={i,'E',j,i,k},u={j,k,'B','A','B','D',i,'A',k};
            auto sx=direct(b,t.substr(0,2))+finish(d,t.substr(0,2))
                +direct(b,t.substr(2))+finish(c,t.substr(2));
            auto sy=direct(a,u.substr(0,2))+finish(c,u.substr(0,2))
                +direct(b,u.substr(2,1))+finish(d,u.substr(2,1))
                +direct(b,u.substr(3,4))+finish(c,u.substr(3,4))+direct(b,u.substr(7));
            if (omit) {
                sx=direct(a,t.substr(3))+finish(c,t.substr(3));
                sy=direct(a,u.substr(0,2))+finish(c,u.substr(0,2))
                    +direct(b,u.substr(2,1))+finish(d,u.substr(2,1))
                    +direct(b,u.substr(3,1))+direct(a,u.substr(8));
            }
            expected.offer({9*(sx+sy),sx,sy,t,u,u});
        }
        assert(expected.top==actual.top);
    }
}

void boundaryCounts() {
    emission::TokenText sample("A B AB BC BA B");
    emission::Starts starts;
    starts.add(sample,sample.text);
    Endings counts;
    counts.add(sample);
    assert(counts.observations.count("AB")==3);
    assert(counts.last.count("AB")==3);
    assert(counts.both.count("AB")==2);
    auto single=(3.+8.*6/9)/(5.+8);
    auto p=(3.+8*single)/11;
    auto q=(2.+8*p)/10;
    assert(std::abs(counts.probability(starts,2,1,false)-p)<1e-12);
    assert(std::abs(counts.probability(starts,2,1,true)-q)<1e-12);
}

void shiftedBoundaries() {
    std::istringstream data("id x y canonical\nabc 8193 4294967297 8589934593\nxyz 8193 96 32\n");
    auto pairs=Breaks::parse(data,true);
    assert(pairs.at("abc").canonical==2*pairs.at("abc").y-1);
    assert(pairs.at("xyz").y==3*pairs.at("xyz").canonical);
    std::istringstream plain("id x y\nabc 8193 96\n");
    auto entry=Breaks::parse(plain,false).at("abc");
    assert(entry.canonical==entry.y);
}

int main() {
    shiftedBoundaries();
    std::mt19937 rng(17837);
    boundaryCounts();
    for (int span=1;span<=5;++span) for (bool omit:{false,true}) segmented(rng,span,omit);
    for (int span=1;span<=5;++span)
        for (bool tied:{true,false}) for (bool norm:{true,false}) for (unsigned n:{1,8,80,20000})
            check(rng,span,tied,norm,n);
}
