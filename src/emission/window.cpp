#include "leaders.hpp"
#include "boundary.hpp"
#include "../runs/window.hpp"

#include <iostream>
#include <iomanip>
#include <memory>

namespace {
using namespace emission;
using Search = runs::window::Inventory;
using Slots = runs::window::Slots;
using Word = std::string;
using Mask = std::uint32_t;

constexpr unsigned groups = runs::window::ranges.size();
constexpr unsigned limitRead = 512, limitStart = 128;

struct Total {
    std::uint64_t count{};
    std::uint64_t associations{};
    double mass{};
    double weighted{};
    double same{};
    double forced{};
    std::array<double,26> first{};
    leaders::Best best{limitRead};
    leaders::Best prefix{limitStart};

    void combine(Total& t) {
        count += t.count;
        associations += t.associations;
        mass += t.mass;
        weighted += t.weighted;
        same += t.same;
        forced += t.forced;
        for (unsigned i=0;i<26;++i) first[i]+=t.first[i];
        best.merge(t.best);
        prefix.merge(t.prefix);
    }
};

using Row = std::array<Total,groups>;
using Bases = std::array<Axis,groups>;

template<bool units>
void scanPair(unsigned pair, Factorization const& f, Search const& stock, Row& row) {
    unsigned a=pair/26, n=pair%26;
    auto one=[](unsigned j){return 1u<<j;};
    if (!(stock.multiple&one(a)) || !(stock.multiple&one(n)) || a==n) return;
    unsigned all=(1u<<26)-1;
    unsigned remaining=all^one(a)^one(n);
    for (unsigned z=0;z<26;++z) if (remaining&one(z))
        for (unsigned c=0;c<26;++c) if (z!=c && (remaining&stock.multiple&one(c))) {
            Bases starts{};
            auto next=remaining^one(z)^one(c);
            for (unsigned m=0;m<26;++m) if (next&one(m))
                for (unsigned k=0;k<26;++k) if (m!=k && (next&one(k))) {
                    Assignment x{a,n,z,c,m,k,0,0};
                    auto p=f.evaluate(x);
                    auto options=next^one(m)^one(k);
                    auto leading=one(a)|one(n)|one(c)|one(k);
                    for (auto eSet=options;eSet;eSet&=eSet-1) {
                        unsigned e=std::countr_zero(eSet);
                        auto mid=leading|one(e)|one(z);
                        auto scale=p.scale*p.variable[0][e];
                        for (auto hSet=options^one(e);hSet;hSet&=hSet-1) {
                            unsigned h=std::countr_zero(hSet);
                            Slots signs{one(a),one(e),one(n),one(z),one(c),one(k),one(m),one(h)};
                            unsigned flags=stock.allow(signs)&~1u;
                            if constexpr (units) flags=runs::window::unitFlags(flags,signs);
                            double value=scale*p.variable[1][h];
                            auto occupied=mid|one(m)|one(h);
                            auto raw=stock.lone&~occupied;
                            auto rest=(stock.lone|stock.absent)&~occupied;
                            unsigned smallO=std::popcount(raw|(stock.closed&~mid));
                            unsigned largeO=std::popcount(rest|(stock.closed&~mid));
                            unsigned smallN=std::popcount(raw|(stock.closed&~leading));
                            unsigned largeN=std::popcount(rest|(stock.closed&~leading));
                            while (flags) {
                                unsigned g=std::countr_zero(flags);
                                flags&=flags-1;
                                auto& target=row[g];
                                starts[g][e]+=value;
                                ++target.count;
                                if (!units && g<7) {
                                    auto first=g<5?smallO:largeO;
                                    auto second=g<5?smallN:largeN;
                                    target.associations+=first*second;
                                    target.weighted+=value*first*second;
                                    target.same+=value*first;
                                    if (second==1) target.forced+=value;
                                }
                                if (value>=target.best.minimum())
                                    target.best.add({leaders::text(f,x,e,h),value});
                            }
                        }
                    }
                }
            for (unsigned g=1;g<groups;++g) {
                auto& target=row[g];
                for (unsigned e=0;e<26;++e) if (auto v=starts[g][e];v>0) {
                    target.mass+=v;
                    target.first[a]+=v;
                    if (v>=target.prefix.minimum())
                        target.prefix.add({leaders::opening(26,((pair*26+z)*26+c)*26+e),v});
                }
            }
        }
}

runs::Alphabet raw(Word const& name) {
    runs::Alphabet out{};
    auto key=Solution(name);
    std::copy(key.capacity.begin(),key.capacity.end(),out.begin());
    return out;
}

void report(Word const& corpus,Word const& context,Row& stats,bool units) {
    std::cout << "model\tcontext\tclass\tlength\treadings\t";
    if (units) std::cout<<"mass\t";
    else std::cout<<"assignments\tmass\tjoint\tshared\tforced\t";
    std::cout<<"event\trank\ttext\tweight\tprobability\n";
    std::cout<<std::setprecision(16);
    for (unsigned i=1;i<(units?runs::window::restrictions.size():groups);++i) {
        auto& target=stats[i];
        auto label=units?runs::window::restrictions[i]:runs::window::constraint[i];
        auto push=[&](Word const& event,unsigned rank,Word const& text,double value) {
            std::cout<<corpus<<'\t'<<context<<'\t'<<label<<'\t'<<(i%2?5:6)<<'\t'<<target.count<<'\t';
            if (units) std::cout<<target.mass<<'\t';
            else std::cout<<target.associations<<'\t'<<target.mass<<'\t'
                          <<target.weighted<<'\t'<<target.same<<'\t'<<target.forced<<'\t';
            std::cout<<event<<'\t'<<rank<<'\t'<<text<<'\t'<<value<<'\t'<<value/target.mass<<'\n';
        };
        auto total=std::accumulate(target.first.begin(),target.first.end(),0.);
        if (!target.count || !std::isfinite(total) || total<=0 || std::abs(1-total/target.mass)>1e-9)
            throw std::logic_error("Incomplete sample");
        unsigned j=0;
        for (auto const& e:target.best.finish()) push("text",++j,e.text,e.mass);
        j=0;
        for (auto const& e:target.prefix.finish()) push("opening",++j,e.text,e.mass);
        for (unsigned k=0;k<26;++k) push("first",k+1,Word(1,char('A'+k)),target.first[k]);
    }
}
}

int main(int argc,char** argv) {
    if (argc!=4 && (argc!=5 || Word(argv[4])!="units"))
        throw std::invalid_argument("Expected corpus, span, context and optionally units");
    bool units=argc==5;
    int span=std::stoi(argv[2]);
    Word context=argv[3];
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    auto p=context=="reset"?linkage::model("build/inputs",argv[1],span):Training("build/inputs",argv[1]).fitted(true);
    Factorization f(p,read_pattern("z13").symbols,"ANz0MK","E[");
    Search stock(raw("z408"),raw("z340"));
    if (f.base!=26 || f.signs!="AENz0K0M0[NAM") throw std::invalid_argument("Unexpected model");
    std::vector<std::unique_ptr<Row>> rows(26*26);
    #pragma omp parallel for schedule(dynamic,1)
    for (int i=0;i<26*26;++i) {
        if (i/26==i%26 || !((units?stock.closed:stock.multiple)&(1u<<(i/26))) || !(stock.multiple&(1u<<(i%26)))) continue;
        rows[i]=std::make_unique<Row>();
        if (units) scanPair<true>(i,f,stock,*rows[i]);
        else scanPair<false>(i,f,stock,*rows[i]);
    }
    Row output;
    for (auto& r:rows) if (r)
        for (unsigned i=1;i<groups;++i) output[i].combine(r->at(i));
    report(Word(argv[1])+argv[2],context,output,units);
}
