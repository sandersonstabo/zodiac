#include "../../src/emission/links.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

bool compatible(Projection const& x,Projection const& y,unsigned mask,unsigned a,unsigned b) {
    for (unsigned i=0;i<5;++i) if (mask>>i&1) {
        if (x[i]/width!=y[i]/width) return false;
        auto shifted=x[i]<width?(x[i]+a)%4:width+((x[i]-width+b)%3);
        if (shifted!=y[i]) return false;
    }
    return true;
}

void compare(Projection const& x,Projection const& y) {
    Counts cap{4,3};
    for (unsigned mask=0;mask<32;++mask) {
        auto u=normalize(x,mask,cap,false),v=normalize(y,mask,cap,false);
        unsigned count=0;
        for (unsigned a=0;a<4;++a) for (unsigned b=0;b<3;++b) count+=compatible(x,y,mask,a,b);
        assert(count*u.denominator==(u.key==v.key?12u:0u));
    }
}

void uniform(Projection const& x) {
    Posterior left,right;
    left.add(x,1);
    std::array<unsigned,4> a{0,1,2,3};
    do {
        std::array<unsigned,3> b{0,1,2};
        do {
            auto y=Projection{uint8_t(a[0]),uint8_t(a[1]),uint8_t(a[2]),uint8_t(8+b[0]),uint8_t(8+b[1])};
            right.add(y,1);
            compare(x,y);
            std::swap(y[1],y[3]);
            compare(x,y);
        } while (std::next_permutation(b.begin(),b.end()));
    } while (std::next_permutation(a.begin(),a.end()));
    for (unsigned mask=0;mask<32;++mask)
        assert(std::abs(overlap(left,right,mask,{4,3},false)-overlap(left,right,mask,{4,3},true))<1e-12);
}

void posterior(double noise) {
    std::string path="ABACDBEAC";
    Wheels w(noise);
    WheelDraw draw(noise);
    State state(w,{5},1);
    for (char a:path) state.nodes[0]=w.step(state.nodes[0],a-'A');
    std::array<double,5> target{},observed{};
    double total=0;
    for (auto const& next:rotations(5)) {
        double p=1;
        for (size_t j=1;j<path.size();++j)
            p*=noise/5+(1-noise)*(next[path[j-1]-'A']==path[j]-'A');
        unsigned pos=0;
        for (int j=0;j<5;++j) {
            if (pos==2) target[j]+=p;
            pos=next[pos];
        }
        total+=p;
    }
    for (unsigned i=0;i<20000;++i) {
        auto pos=draw.position(w,state.nodes[0],(i+.5)/20000);
        observed[pos[2]]+=1./20000;
    }
    for (int j=0;j<5;++j) assert(std::abs(target[j]/total-observed[j])<0.0005);
    Stream rng(99);
    for (unsigned i=0;i<5;++i) state.key[i]=i;
    for (unsigned k=0;k<80;++k) {
        auto result=draw.sample(w,state,{0,2,3,4,1},rng);
        assert(result[0]==0);
        std::sort(result.begin(),result.end());
        for (unsigned j=0;j<5;++j) assert(result[j]==j);
    }
}

int main() {
    uniform({0,1,3,8,10});
    posterior(0.33);
    posterior(0.85);
    posterior(1.);
    std::cout<<"Cyclic alignments, integrated uniform slots and conditional rotations verified\n";
}
