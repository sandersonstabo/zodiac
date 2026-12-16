#include "controls.hpp"
#include "../reading.hpp"
#include <iostream>
#include <numeric>

namespace intervals {

const Freedom lookup;
using Count = uint64_t;

struct Statistics {
    std::array<Count,tests> small{}, large{};
    std::array<Count,256> joint{};
    std::array<Count,421> units{};
    std::array<Count,6> cover{};

    void add(const Arrangement& sample) {
        Facts left(sample.small), right(sample.large);
        auto n=lookup.freeUnits(sample), m=lookup.minimum(sample);
        ++units[n];
        ++cover[m];
        ++small[left.flags];
        ++large[right.flags];
        unsigned code=(unsigned(left.flags==31))|(((right.flags&15)==15)<<1)
            |((right.flags==31)<<2)|((n>=38)<<3)|((m>=2)<<4)
            |((left.order==4)<<5)|((right.order==3)<<6)|((m>0)<<7);
        ++joint[code];
    }

    void combine(const Statistics& other) {
        auto sum=[](auto& a,const auto& b) {for (unsigned i=0; i<a.size(); ++i) a[i]+=b[i];};
        sum(small,other.small);
        sum(large,other.large);
        sum(joint,other.joint);
        sum(units,other.units);
        sum(cover,other.cover);
    }

    void report(std::string name, const mpz_class& population) const {
        auto row=[&](std::string category, unsigned test, const auto& count) {
            std::cout<<name<<'\t'<<category<<'\t'<<test<<'\t'<<count<<'\n';
        };
        row("population",0,population);
        auto features=[&](std::string category,const auto& a) {
            for (unsigned i=0; i<a.size(); ++i) {
                Count sum=0;
                for (unsigned j=0; j<a.size(); ++j) if ((i&j)==i) sum+=a[j];
                row(category,i,sum);
            }
        };
        features("short",small);
        features("long",large);
        features("both",joint);
        for (unsigned i=0; i<units.size(); ++i) if (units[i]) row("units",i,units[i]);
        for (unsigned i=0; i<cover.size(); ++i) row("minimum",i,cover[i]);
        std::cout.flush();
    }
};

void continuous(std::string name, std::string_view s) {
    auto row=[&](std::string category, unsigned test, Count count) {
        std::cout<<name<<'\t'<<category<<'\t'<<test<<'\t'<<count<<'\n';
    };
    auto windows=[&](unsigned n) {
        std::array<Count,33> kinds{};
        std::array<Count,tests> features{};
        std::vector<unsigned> matches;
        for (unsigned i=0; i+n<=s.size(); ++i) {
            std::array<unsigned,256> histogram{};
            unsigned distinct=0;
            auto part=s.substr(i,n);
            for (unsigned char sign:part) distinct+=!histogram[sign]++;
            ++kinds[distinct];
            if (distinct!=(n==13?8:29) || std::ranges::count(histogram,2u)!=3 ||
                std::ranges::count(histogram,3u)!=int(n==13)) continue;
            matches.push_back(i);
            unsigned flags=Facts(Layout::read(part)).flags;
            for (unsigned t=0; t<tests; ++t) if ((flags&t)==t) ++features[t];
        }
        auto w=std::to_string(n);
        for (unsigned i=0; i<=n; ++i) row("distinct"+w,i,kinds[i]);
        for (unsigned i=0; i<tests; ++i) row("window"+w,i,features[i]);
        return matches;
    };
    auto a=windows(13), b=windows(32);
    Count pairs=0, exact=0;
    for (unsigned i:a) for (unsigned j:b) if (i+13<=j || j+32<=i) {
        ++pairs;
        auto l=s.substr(i,13), r=s.substr(j,32);
        int overlap=0, sharedPairs=0;
        for (char sign:Pattern(l).distinct) {
            auto k=std::ranges::count(r,sign);
            if (k==1) {
                ++overlap;
                auto copies=std::ranges::count(l,sign);
                if (copies==3) { overlap=-100; break; }
                sharedPairs+=copies==2;
            } else if (k) { overlap=-100; break; }
        }
        exact+=overlap==5 && sharedPairs==2;
    }
    row("pairs",0,pairs);
    row("pairs",1,exact);
}

constexpr unsigned blocks=256;
constexpr unsigned batch=32768;

template<class Run>
std::array<Statistics,2> repeat(unsigned seed, Run run) {
    std::vector<std::array<Statistics,2>> samples(blocks);
    #pragma omp parallel for schedule(static)
    for (unsigned i=0; i<blocks; ++i) {
        Random gen(seed*blocks+i);
        auto& result=samples[i];
        for (unsigned j=0; j<batch; ++j) run(gen,result);
    }
    std::array<Statistics,2> overall;
    for (auto& s:samples) for (unsigned i=0; i<2; ++i) overall[i].combine(s[i]);
    return overall;
}

}

int main() {
    using namespace intervals;
    std::cout<<"sample\tmeasurement\tcondition\tcount\n";
    auto a=read_pattern("z13").symbols, b=read_pattern("z32").symbols;
    auto printed=recorded(a,b);
    if (lookup.freeUnits(printed)!=38 || lookup.minimum(printed)!=2 ||
        Facts(printed.small).order!=4 || Facts(printed.large).order!=3)
        throw std::runtime_error("Inconsistent recorded features");
    std::string z408=read_pattern("z408").symbols.substr(0,390);
    std::string z340=read_pattern("z340").symbols;
    auto route=reading_order("z340");
    auto decoded=in_order(z340,route);
    continuous("z408",z408);
    continuous("z340",z340);
    continuous("route",decoded);
    repeat(814,[&](Random& gen,auto& s){s[0].add(shuffled(gen));})[0].report("shuffle",mpz_class(900900)*13592880*65780);
    Route id{}, other{};
    std::iota(id.begin(),id.end(),0);
    for (unsigned i=0; i<route.size(); ++i) other[route[i]]=i;
    auto run=[&](std::string name, const std::string& text, Window w, unsigned seed, bool both=false) {
        Sampler sampler(text,w);
        auto results=repeat(seed,[&](Random& gen,auto& s) {
            Selection cells;
            sampler.draw(gen,[&](Portion p){cells.add(p);});
            s[0].add(arranged(cells,id));
            if (both) s[1].add(arranged(cells,other));
        });
        results[0].report(name,sampler.total());
        if (both) results[1].report("route_mixed",sampler.total());
    };
    run("408_mixed",z408,Window::interleaved,815);
    run("340_mixed",z340,Window::interleaved,816,true);
    run("408_halves",z408,Window::halves,817);
    run("340_halves",z340,Window::halves,818);
    run("route_halves",decoded,Window::halves,819);
}
