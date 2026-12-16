#pragma once

#include "../routes.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <string>

namespace diagonal {
using routes::Order;
constexpr std::string_view shared="AEM[z";

inline Order crop(Order const& order,size_t n) {
    Order result;
    for (auto i:order) if (i<n) result.push_back(i);
    if (result.size()!=n) throw std::invalid_argument("Missing occupied cells");
    return result;
}

inline Order projected(size_t n,int d) {
    return crop(routes::diagonal(9,17,17,0,d),n);
}

inline Order weave(unsigned d) {
    Order order;
    for (unsigned i=0;i<17;++i) {
        order.push_back(i);
        auto j=(i+d)%17;
        if (j<15) order.push_back(17+j);
    }
    return order;
}

inline void verify() {
    auto published=reading_order("z340");
    published.resize(153);
    if (projected(153,2)!=published || projected(32,2)!=weave(2))
        throw std::logic_error("Reading sequence disagrees");
}

using Sites=std::array<unsigned,5>;
struct Span {
    unsigned linear,circular;
    auto operator<=>(Span const&) const = default;
};

inline Span span(Sites const& sites,Order const& rank) {
    unsigned lo=32,hi=0;
    uint32_t bits=0;
    for (unsigned i:sites) {
        unsigned at=rank[i];
        lo=std::min(at,lo);
        hi=std::max(at,hi);
        bits|=uint32_t{1}<<at;
    }
    unsigned gap=32-hi+lo,prev=lo;
    for (bits&=bits-1;bits;bits&=bits-1) {
        unsigned j=std::countr_zero(bits);
        gap=std::max(gap,j-prev);
        prev=j;
    }
    return {1+hi-lo,33-gap};
}

inline unsigned rowLength(Sites const& sites,bool second) {
    unsigned lo=32,hi=0;
    for (auto i:sites) if ((i>=17)==second) {
        lo=std::min(lo,i);
        hi=std::max(hi,i);
    }
    return lo==32?0:hi-lo+1;
}

struct Test {
    std::string family;
    unsigned step;
    Order order,rank;
    Test(std::string text,unsigned d,Order const& positions) :
        family(std::move(text)),step(d),order(positions),rank(routes::inverse(order)) {}
};

inline std::vector<Test> orders() {
    std::vector<Test> values;
    values.emplace_back("print",0,routes::stride(32,1));
    for (int d=1;d<17;++d) values.emplace_back("projection",d,projected(32,d));
    for (int d=1;d<17;++d) values.emplace_back("native",d,routes::diagonal(2,17,15,0,d));
    for (int d=0;d<17;++d) values.emplace_back("weave",d,weave(d));
    return values;
}

using Measurements=std::array<Span,6>;

inline Measurements measure(std::vector<Test> const& options,Sites const& sites) {
    Measurements best;
    best.fill({33,33});
    auto update=[&](unsigned group,Span size) {
        best[group].linear=std::min(best[group].linear,size.linear);
        best[group].circular=std::min(best[group].circular,size.circular);
    };
    for (auto const& rule:options) {
        auto s=span(sites,rule.rank);
        if (rule.family=="projection") {
            if (rule.step==2) update(0,s);
            update(1,s);
            update(2,s);
        }
        if (rule.family=="native") {
            update(2,s);
            update(3,s);
        }
        if (rule.family=="weave") update(4,s);
        if (rule.family=="print") update(5,s);
    }
    return best;
}
}
