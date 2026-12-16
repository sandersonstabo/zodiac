#include "../../src/emission/merge.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

double truth(Spec const& s,std::string const& cipher,std::string const& message,
             std::string const& plain,std::string const& other,double q) {
    double weight=std::exp(logScore(profiles({{cipher,plain},{message,other}},s.capacity),s.error));
    for (unsigned c=0;c<3;++c) {
        std::string path;
        for (unsigned j=0;j<plain.size();++j) if (plain[j]=='A'+c) path+=cipher[j];
        if (path.empty()) continue;
        History h;
        h.add(path);
        auto base=Profile(s.capacity[c],h).likelihood(s.error);
        weight*=1-q+(h.names.size()==1?q/base:0);
    }
    return weight;
}

double ratio(Kernel const& k,Spec const& s,std::string const& x,std::string const& y,
             std::string const& letters,double q,bool first) {
    Observation data(first?x:y,first?y:x);
    Observation reference(x,y);
    Wheels wheels(s.error);
    Restricted r(wheels,s.capacity,k.base);
    Restriction rule(k,s.error,q);
    double result=1.;
    for (unsigned pos=0;pos<data.path.size();++pos) {
        auto cell=data.path[pos];
        if (pos==data.boundary) r.reset(wheels,k.base);
        auto id=reference.labels.find(data.labels[cell.id]);
        unsigned a=letters[id]-'A';
        if ((pos<data.boundary)==first) {
            result*=rule.weight(r,wheels,cell,a);
            if (!result) return 0;
            rule.record(r,wheels,cell,a);
        } else {
            auto& node=r.nodes[a];
            unsigned ord=cell.first?wheels[node].seen:r.key[cell.id]%width;
            if (cell.first) r.key[cell.id]=a*width+ord;
            result*=wheels[node].chance[ord];
            node=wheels.step(node,ord);
        }
    }
    return result;
}

void compare(Kernel const& k,Spec const& s,std::string const& x,std::string const& y) {
    auto ids=Observation(x,y).labels;
    for (unsigned key=0;key<linkage::cells(3,ids.size());++key) {
        std::string letters;
        Counts counts{};
        unsigned n=key;
        bool fit=true;
        for (size_t j=0;j<ids.size();++j) {
            letters+=char('A'+n%3);
            fit&=++counts[n%3]<=s.capacity[n%3];
            n/=3;
        }
        if (!fit) continue;
        auto plain=x,other=y;
        for (auto& c:plain) c=letters[ids.find(c)];
        for (auto& c:other) c=letters[ids.find(c)];
        for (double q:{0.,.2,.75,1.}) {
            double expected=truth(s,x,y,plain,other,q);
            for (bool first:{true,false}) {
                auto p=ratio(k,s,x,y,letters,q,first);
                assert(std::abs(expected-p)<=expected*1.e-10);
            }
        }
    }
}

int main() {
    linkage::Model p(3,1);
    p.probabilities[1]={.2,.3,.5};
    p.validate();
    for (double error:{.01,.33,.85,1.}) {
        Spec s{"toy",{1,2,4},error,Operation::reading};
        Kernel k(p,s.capacity);
        compare(k,s,"XXYXXYYY","VUXWXXZ");
        compare(k,s,"ZXYRZX","TZUMXTYR");
        compare(k,s,"QRSSQTTT","SSSTTTQRRRR");
    }
    std::cout<<"Mixed short-side sign use matches exact combined profiles in both orders\n";
}
