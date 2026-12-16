#pragma once

#include "../diagonal/shape.hpp"
#include "sequence.hpp"

namespace emission {
struct Route {
    std::string name;
    routes::Order x,y;
    Route inverse() const { return {name,routes::inverse(x),routes::inverse(y)}; }
};

inline std::vector<Route> panel() {
    auto x=routes::stride(13,1),y=routes::stride(32,1),alt=routes::diagonal(2,17,15,0);
    return {{"printed",x,y},{"native",routes::stride(13,2),alt},
        {"projection",diagonal::projected(13,2),diagonal::projected(32,2)},
        {"long",x,alt},{"left",x,routes::diagonal(2,17,15,0,14)}};
}

struct Pair {
    std::string cipher,x,y,first,second;
    unsigned start,finish;
    Pair apply(Route const& r) const {
        return {cipher,in_order(x,r.x),in_order(y,r.y),
            first.empty()?first:in_order(first,r.x),second.empty()?second:in_order(second,r.y),start,finish};
    }
    Observation reading() const { return Observation(x,y); }
    Pair shuffled(uint64_t seed) const {
        std::mt19937_64 gen(seed);
        auto randomize=[&](std::string const& s){
            auto names=Observation(s,"").labels;
            for (size_t j=names.size();j>1;--j) std::swap(names[j-1],names[gen()%j]);
            return names;
        };
        auto a=randomize(x),b=randomize(y);
        std::string out=y;
        for (char& c:out) {
            auto ix=b.find(c);
            c=ix<5?a[ix]:char(ix-5);
            if (ix>=5 && x.find(c)!=x.npos) throw std::logic_error("Nonprintable source sign");
        }
        return {cipher,x,out,"","",start,finish};
    }
};

inline std::vector<Pair> examples(std::string const& code,unsigned n) {
    if (code=="target") return {{code,read_pattern("z13").symbols,read_pattern("z32").symbols,"","",0,0}};
    auto message=read_solution(code);
    auto full=message.window(0,message.size());
    std::vector<std::pair<unsigned,unsigned>> ties;
    std::string_view s=full.cipher;
    for (unsigned i=0;i+13<=s.size();++i) {
        auto names=Observation(s.substr(i,13),"").labels;
        for (unsigned j=0;j+32<=s.size();++j) {
            if (j<i+13 && i<j+32) continue;
            auto y=s.substr(j,32);
            if (std::count_if(names.begin(),names.end(),[&](char c){return y.find(c)!=y.npos;})==5)
                ties.emplace_back(i,j);
        }
    }
    if (ties.size()<n) throw std::invalid_argument("Too few training pairs");
    std::vector<Pair> rows;
    for (size_t t=0;t<n;++t) {
        auto [i,j]=ties[(2*t+1)*ties.size()/(2*n)];
        auto a=message.window(i,13),b=message.window(j,32);
        rows.push_back({code,a.cipher,b.cipher,a.literal,b.literal,i+1,j+1});
    }
    return rows;
}

struct Batches {
    double sum{},sq{},max{};
    unsigned n{};
    void add(double value) {
        sum+=value;
        sq+=value*value;
        max=std::max(max,value);
        ++n;
    }
    double logMean() const {return std::log(sum/n);}
    double rse() const {return std::sqrt(std::max(0.,(n*sq/(sum*sum)-1)/(n-1)));}
    double share() const {return max/sum;}
};

inline double printedError(std::string const& code) {
    if (code=="z408") return fitted(code).error;
    auto s=read_pattern(code).symbols;
    return fit(profiles({{s,Solution(code).decode(s)}},inventory(code))).error;
}

struct Settings {
    std::string model;
    Counts capacity;
    double solved,before;
    explicit Settings(std::string name)
        : model(name),capacity(inventory(model)),solved(fitted(model).error),before(printedError(model)) {}
};

struct BatchRun {
    Kernel kernel;
    Filter filter;
    Wheels usual,printed,uniform;
    double fit,alternative;
    BatchRun(linkage::Model const& p,Settings const& setting,unsigned n)
        : kernel(p,setting.capacity),filter(kernel,n),usual(setting.solved),printed(setting.before),
          uniform(1),fit(setting.solved),alternative(setting.before) {}

    BatchRun(BatchRun const&) = delete;
    BatchRun& operator=(BatchRun const&) = delete;

    void trim() {
        if (usual.size()>40000) usual=Wheels(fit);
        if (printed.size()>40000) printed=Wheels(alternative);
    }

    std::array<Batches,3> measure(Pair const& pair,Route const& rule,uint64_t seed,unsigned batches) {
        auto data=pair.apply(rule).reading();
        Sequence seq(data,rule.x,rule.y);
        std::array<Batches,3> result{};
        std::mt19937_64 generator(seed);
        for (unsigned t=0;t<batches;++t) {
            trim();
            auto a=filter.run(usual,data,generator());
            result[0].add(std::exp(a.pair));
            double ratio=0;
            auto b=filter.run(uniform,data,generator(),[&](auto const& s,double w){
                ratio+=w*seq.factor(s,printed,kernel);
            });
            result[1].add(std::exp(b.pair));
            result[2].add(std::exp(b.pair)*ratio);
        }
        return result;
    }
};
}
