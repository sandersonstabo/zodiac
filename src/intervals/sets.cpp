#include "sets.hpp"
#include <iostream>
#include <map>

namespace intervals {
using Count=uint64_t;
using Tallies=std::array<Count,4>;
enum Filter : unsigned { general, moderate, tight, endOrder, strictOrder, sameSpans, identical, categories };
constexpr std::array<const char*,categories> names{"all","mean","actual","mean_order","actual_order","spans","fixed"};

struct Row {
    Count cases{}, two{};
    std::array<std::array<Count,65>,4> result{};
    void add(const std::array<unsigned,4>& n) {
        for (unsigned j=0; j<4; ++j) ++result[j][n[j]];
    }
    void sum(const Row& other) {
        for (unsigned j=0; j<4; ++j)
        for (unsigned k=0; k<=64; ++k) result[j][k]+=other.result[j][k];
    }
    Count passes(unsigned j) const {
        return std::accumulate(result[j].begin()+38,result[j].end(),Count(0));
    }
};
using Totals=std::array<Row,categories>;

struct Entry {
    Sites sites;
    Totals rows{};
    unsigned open;
    explicit Entry(Sites s) : sites(s),open(freePairs(gaps(s))) {}
};

struct Kind {
    Layout layout;
    unsigned flags;
};

template<class F>
void each(unsigned bits,F f) {
    for (;bits;bits&=bits-1) f(std::countr_zero(bits));
}

void measure(Entry& entry,const std::vector<Kind>& layouts, const Freedom& check) {
    Compact space(entry.sites);
    if (space.n!=entry.open) throw std::logic_error("Gap total mismatch");
    Layout l;
    Bits omit=mask(entry.sites);
    auto note=[&](const Layout& layout) {
        entry.rows[general].add(space.counts(layout));
    };
    addPairs<0>(~omit,l,note);
    for (auto& item:layouts) if (!(mask(item.layout)&omit)) {
        auto n=space.counts(item.layout);
        if (n[0]!=check.freeUnits({{},item.layout,entry.sites}))
            throw std::logic_error("Wrong number of free assignments");
        each(item.flags,[&](unsigned j){ entry.rows[j].add(n); });
    }
}

void print(std::string category, unsigned index, std::string condition, const Tallies& values) {
    std::cout<<category<<'\t'<<index<<'\t'<<condition;
    for (auto n:values) std::cout<<'\t'<<n;
    std::cout<<'\n';
}
}

int main(){
    using namespace intervals;
    auto z32=read_pattern("z32").symbols;
    auto real=recorded(read_pattern("z13").symbols,z32);
    Freedom check;
    std::vector<Bits> forcingSets;
    std::vector<Entry> candidates;
    std::map<unsigned,Count> openCounts;
    std::vector<Kind> layouts;
    Totals overall{};
    siteSets([&](Sites s) {
        auto g=gaps(s);
        auto forced=forcing(g);
        if (forced!=(check.minimum({{},{},s})>=2)) throw std::logic_error("Gap predicate mismatch");
        Freedom::Units forbidden;
        for (unsigned site:s) forbidden|=check.hit[site];
        if (freePairs(g)!=420-forbidden.count()) throw std::logic_error("Gap count mismatch");
        if (!forced) return;
        ++openCounts[freePairs(g)];
        forcingSets.push_back(mask(s));
        if (freePairs(g)>=38) candidates.emplace_back(s);
    });
    auto order=Facts(real.large).order;
    Count population=0;
    enumerate(32,[&](const Layout& layout) {
        ++population;
        Facts f(layout);
        if ((f.flags&15)!=15) return;
        unsigned bits=1u<<moderate;
        if (f.flags==31) bits|=1u<<tight;
        if (f.order==order) {
            bits|=1u<<endOrder;
            if (f.flags==31) bits|=1u<<strictOrder;
        }
        if (spans(layout)) bits|=1u<<sameSpans;
        if (layout.pairs==real.large.pairs) bits|=1u<<identical;
        layouts.push_back({layout,bits});
    });
    std::vector<unsigned> qualified(layouts.size());
    #pragma omp parallel for schedule(static)
    for (unsigned j=0; j<layouts.size(); ++j) {
        unsigned count=0;
        Bits pairSites=mask(layouts[j].layout);
        for (Bits s:forcingSets) count+=!(s&pairSites);
        qualified[j]=count;
    }
    for (unsigned j=0; j<layouts.size(); ++j)
        each(layouts[j].flags,[&](unsigned k){
            overall[k].cases+=65780;
            overall[k].two+=qualified[j];
        });
    overall[general].cases=population*65780;
    overall[general].two=forcingSets.size()*4440150;
    #pragma omp parallel for schedule(dynamic)
    for (auto& entry:candidates) measure(entry,layouts,check);
    std::cout<<"group\tindex\tcondition\tnormal\treverse_r\treverse_i\tboth\n";
    for (auto [n,count]:openCounts) print("sets",n,"two",{count,0,0,0});
    for (auto& e:candidates) {
        std::string sites;
        for (unsigned i:e.sites) sites+=(sites.empty()?"":",")+std::to_string(i+1);
        for (unsigned j=0; j<categories; ++j) {
            Row& r=e.rows[j];
            overall[j].sum(r);
            Tallies t{};
            for (unsigned k=0; k<4; ++k) t[k]=r.passes(k);
            print(sites,e.open,names[j],t);
        }
        if (mask(e.sites)==mask(real.shared)) {
            auto c=Compact(e.sites).counts(real.large);
            print("recorded",e.open,"fixed",{c[0],c[1],c[2],c[3]});
        }
    }
    for (unsigned j=0; j<categories; ++j) {
        Row& r=overall[j];
        print("population",0,names[j],{r.cases,r.two,0,0});
        Tallies t{};
        for (unsigned k=0; k<4; ++k) t[k]=r.passes(k);
        print("pass",38,names[j],t);
        for (unsigned n=38; n<=64; ++n) {
            for (unsigned k=0; k<4; ++k) t[k]=r.result[k][n];
            print("choices",n,names[j],t);
        }
    }
}
