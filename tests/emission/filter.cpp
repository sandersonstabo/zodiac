#include "../../src/emission/sequence.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

double exact(Kernel const& k,double e,Observation const& obs,Sequence const& schedule) {
    unsigned length=obs.labels.size();
    auto keys=linkage::cells(k.base,length);
    double p=0;
    Wheels independent(1),test(e);
    for (size_t i=0;i<keys;++i) {
        State s(independent,k.sizes,k.base);
        auto t=i;
        std::array<unsigned,26> counts{};
        bool valid=true;
        double factor=1;
        for (unsigned j=0;j<length;++j) {
            unsigned a=t%k.base;
            t/=k.base;
            if (counts[a]==k.sizes[a]) {
                valid=false;
                break;
            }
            factor*=k.sizes[a]-counts[a];
            s.key[j]=a*width+counts[a]++;
        }
        if (!valid) continue;
        double language=1;
        for (unsigned j=0;j<obs.path.size();++j) {
            if (j==obs.boundary) s.context=0;
            unsigned a=s.key[obs.path[j].id]/width;
            language*=k.row(s,j<obs.boundary?j:j-obs.boundary)[a];
            s.context=(s.context*k.base+a)%k.modulus;
            factor/=k.sizes[a];
        }
        std::string x,y,tx,ty;
        for (unsigned j=0;j<schedule.order.size();++j) {
            auto id=schedule.order[j].id;
            (j<schedule.boundary?x:y)+=obs.labels[id];
            (j<schedule.boundary?tx:ty)+='A'+s.key[id]/width;
        }
        double emission=std::exp(logScore(profiles({{x,tx},{y,ty}},k.sizes),e));
        assert(std::abs(schedule.factor(s,test,k)*factor-emission)<1e-13);
        p+=language*emission;
    }
    return p;
}

void compare(Kernel const& k,double e,Observation const& obs) {
    auto n=obs.path.size()-obs.boundary;
    std::vector<size_t> x(obs.boundary),y(n);
    std::iota(x.begin(),x.end(),0);
    std::iota(y.begin(),y.end(),0);
    Sequence ordered(obs,x,y);
    std::reverse(y.begin(),y.end());
    std::rotate(x.begin(),x.begin()+1,x.end());
    Sequence printed(obs,x,y);
    auto answer=exact(k,e,obs,ordered),second=exact(k,e,obs,printed);
    Wheels test(e),independent(1);
    Filter run(k,2048);
    double sum=0,other=0;
    for (unsigned i=0;i<128;++i) {
        sum+=std::exp(run.run(test,obs,34345+i).pair);
        double correction=0;
        auto out=run.run(independent,obs,87815+i,[&](State const& s,double w){
            correction+=w*printed.factor(s,test,k);
        });
        other+=std::exp(out.pair)*correction;
    }
    assert(std::abs(sum/(answer*128)-1)<0.025);
    assert(std::abs(other/(second*128)-1)<0.025);
}

int main() {
    linkage::Model p(3,3);
    p.probabilities[1]={.25,.44,.31};
    p.probabilities[2]={.3,.5,.2,.6,.35,.05,.2,.15,.65};
    p.probabilities[3]={.1,.8,.1,.4,.3,.3,.15,.6,.25,.2,.3,.5,.5,.16,.34,.19,.41,.4,
        .08,.31,.61,.5,.4,.1,.3,.58,.12};
    p.validate();
    Kernel k(p,{3,2,2});
    for (double e:{0.28,0.66,1.}) {
        compare(k,e,Observation("QRSQ","RTQT"));
        compare(k,e,Observation("QSR","UUTTQ"));
    }
    std::cout<<"Estimates checked against every compatible key in both orders\n";
}
