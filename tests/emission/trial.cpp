#include "../../src/emission/trial.hpp"
#include <cassert>

using namespace emission;

int main() {
    auto target=examples("target",1).at(0);
    auto changes=trial::Exchange::alternatives();
    bool selected=false;
    std::vector<unsigned> keys;
    for (auto const& swap:changes) {
        auto links=trial::common(target.y,target.x);
        auto y=swap.apply(target.y,links);
        if (swap.code()==52431) {
            assert(trial::common(y,target.x)=="zAEM[");
            selected=true;
        }
        assert(swap.apply(y,links)==target.y);
        assert(std::find(keys.begin(),keys.end(),swap.code())==keys.end());
        keys.push_back(swap.code());
    }
    assert(selected && keys.size()==16);
    std::array<std::string,5> orders{"[AMEz","AE[zM","EzAM[","zME[A","M[zAE"};
    for (unsigned i=0;i<orders.size();++i) {
        auto y=trial::shift(target.y,trial::common(target.x,target.y),i);
        assert(trial::common(y,target.x)==orders[i]);
    }
    for (auto const& code:{"z340","z408"}) {
        auto m=inventory(code);
        auto message=read_solution(code);
        for (auto const& item:trial::examples(code)) {
            auto const& p=item.pair;
            auto links=item.links();
            auto ordered=trial::common(p.y,p.x);
            for (auto const& swap:changes) {
                auto y=swap.apply(p.y,ordered);
                unsigned fixed=0;
                for (auto a:ordered) fixed+=y[p.y.find(a)]==a;
                assert(fixed==(swap.code()==12345?5:1));
                assert(swap.apply(y,ordered)==p.y);
                auto original=Observation(p.y,""),other=Observation(y,"");
                for (size_t t=0;t<p.y.size();++t) {
                    assert(original.path[t].id==other.path[t].id);
                    if (ordered.find(p.y[t])==ordered.npos) assert(y[t]==p.y[t]);
                }
            }
            auto existing=message.window(p.start-1,13);
            assert(item.possible(m));
            assert(Solution(code).decode(p.x)==existing.literal);
            assert(p.start+13<=p.finish || p.finish+32<=p.start);
            for (auto name:links) {
                auto j=p.x.find(name);
                assert(p.x[j]==existing.cipher[j]);
            }
            for (unsigned shift=0;shift<5;++shift) {
                auto rotated=trial::shift(p.y,links,shift);
                assert(trial::shift(rotated,links,5-shift)==p.y);
                auto original=Observation(p.y,""),later=Observation(rotated,"");
                auto joint=item.data(shift);
                for (unsigned j=0;j<32;++j) {
                    assert(original.path[j].id==later.path[j].id);
                    auto id=joint.path[13+j].id;
                    assert(joint.labels[id]==rotated[j]);
                    if (id<8) assert((p.first[p.x.find(rotated[j])]==p.second[j])==(shift==0));
                    else assert(rotated[j]==p.y[j]);
                }
            }
        }
    }
    trial::Prediction a{},b{};
    a[0][0]=.75;
    a[0][1]=.25;
    b[0][1]=.5;
    b[0][2]=.5;
    trial::Evidence e;
    e.add(a,1,0);
    e.add(b,2,1);
    e.add(a,1,0);
    auto s=e.score(0,'C');
    assert(s.winner==0 && s.first==0 && s.second==1 && s.rank==3);
    assert(s.truth==.25 && s.cross==.625 && s.distance==.75);
    assert(e.score(0,'A').cross==.375);
    linkage::Model p(26,1);
    std::fill(p.probabilities[1].begin(),p.probabilities[1].end(),1./26);
    Counts m{};
    m.fill(2);
    Kernel k(p,m);
    Population<Restricted> particles(8192);
    Observation data("abcdaefaghdce","dghyxgged");
    auto recovered=trial::recover(k,.5,data,particles,8,21);
    for (auto const& row:recovered.pooled.totals) {
        assert(std::abs(std::accumulate(row.begin(),row.end(),0.)/recovered.pooled.weight-1)<1.e-9);
        for (double x:row) assert(std::abs(x/recovered.pooled.weight-1./26)<.012);
    }
}
