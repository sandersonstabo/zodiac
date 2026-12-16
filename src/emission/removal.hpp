#pragma once

#include "neighbor.hpp"
#include <bit>

namespace emission::removal {

constexpr std::string_view links="[AMEz";
constexpr std::array<std::string_view,3> orders{"123","132","312"};
constexpr unsigned triples=26*26*26;
constexpr unsigned opening=triples+maxCells*26;
constexpr unsigned length=opening+4;

struct Selection {
    unsigned subset;
    std::string order;
    bool details() const {return subset==0 || subset==7 || subset==24 || subset==31;}

    Observation apply(Pair const& pair) const {
        if (subset>=32 || !std::ranges::count(orders,order)) throw std::invalid_argument("Invalid exchange selection");
        auto sites=neighbor::neighborhoods(pair,true);
        auto x=sites.at(0).rearrange(pair.x,order);
        auto y=pair.y;
        for (unsigned i=0;i<links.size();++i) if (!(subset>>i&1u)) {
            char source=links[i],dest=char('1'+i);
            if (std::count(y.begin(),y.end(),source)!=1 || x.find(dest)!=x.npos || y.find(dest)!=y.npos)
                throw std::invalid_argument("Renaming would alter another sign");
            y.at(y.find(source))=dest;
        }
        Observation data(x,y);
        if (data.labels.size()!=37-std::popcount(subset) || !data.labels.starts_with("AENz0KM["))
            throw std::logic_error("Unexpected pattern after removing links");
        return data;
    }
};

inline std::string triple(unsigned id) {
    if (id>=triples) throw std::invalid_argument("Not a three-letter code");
    std::string text(3,'A');
    for (int i=2;i>=0;--i,id/=26) text[i]=char('A'+id%26);
    return text;
}

struct Hist {
    std::vector<double> p;
    explicit Hist(bool details) : p(details?length:0) {}

    void record(Observation const& data,State const& s,double w) {
        if (p.empty()) return;
        auto letter=[&](unsigned pos){return unsigned(s.key[data.path[pos].id]/width);};
        unsigned code=(unsigned(s.key[7]/width)*26+letter(0))*26+letter(7);
        p[code]+=w;
        for (unsigned j=0;j<maxCells;++j) p[triples+26*j+letter(j)]+=w;
        auto phrase=[&](unsigned pos){
            constexpr std::string_view of="OFTHE";
            for (unsigned i=0;i<of.size();++i) if (letter(pos+i)!=unsigned(of[i]-'A')) return false;
            return true;
        };
        bool first=phrase(0),second=phrase(38);
        if (first) p[opening]+=w;
        if (second) p[opening+1]+=w;
        if (first && second) p[opening+2]+=w;
        if (!first && !second) p[opening+3]+=w;
    }
};

struct Block {
    Hist hist;
    double x{},both{};
    explicit Block(bool details):hist(details) {}
};

struct Probability {
    double estimate,se,left,right;
};

struct Summary {
    Batches x,total;
    std::array<Batches,2> halves;
    std::vector<Probability> predictions;

    explicit Summary(std::vector<Block> const& blocks) {
        if (blocks.size()<2 || blocks.size()%2) throw std::invalid_argument("Unequal halves");
        auto n=blocks.front().hist.p.size();
        for (unsigned i=0;i<blocks.size();++i) {
            auto const& b=blocks[i];
            if (b.hist.p.size()!=n || !(b.x>0) || !(b.both>0) || !std::isfinite(b.both) || !std::isfinite(b.x))
                throw std::invalid_argument("Invalid observation weight");
            x.add(b.x);
            total.add(b.both);
            halves[i%2].add(b.both);
        }
        if (!n) return;
        predictions.resize(n);
        for (unsigned j=0;j<n;++j) {
            double split[2]{};
            for (unsigned i=0;i<blocks.size();++i) split[i%2]+=blocks[i].both*blocks[i].hist.p[j];
            double mean=(split[0]+split[1])/total.sum,ss=0;
            for (auto const& b:blocks) {
                double r=b.both*(b.hist.p[j]-mean);
                ss+=r*r;
            }
            predictions[j]={mean,std::sqrt(ss*total.n/(total.n-1))/total.sum,
                            split[0]/halves[0].sum,split[1]/halves[1].sum};
        }
        auto validate=[&](unsigned j,unsigned size) {
            double sum=0;
            for (unsigned i=0;i<size;++i) sum+=predictions.at(j+i).estimate;
            if (std::abs(sum-1)>1.e-8) throw std::runtime_error("Incomplete forecast");
        };
        validate(0,triples);
        for (unsigned j=0;j<maxCells;++j) validate(triples+26*j,26);
    }
};

}
