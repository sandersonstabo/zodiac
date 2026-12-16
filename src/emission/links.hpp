#pragma once

#include "panel.hpp"
#include <bit>
#include <unordered_map>

namespace emission {
using Projection=std::array<uint8_t,5>;
using Histogram=std::unordered_map<uint64_t,double>;
using Scores=std::array<double,32>;

inline uint64_t pack(Projection const& symbols) {
    uint64_t out=0;
    for (unsigned i=0;i<5;++i) out|=uint64_t(symbols[i])<<(8*i);
    return out;
}

inline Projection unpack(uint64_t code) {
    Projection out{};
    for (unsigned i=0;i<5;++i) out[i]=uint8_t(code>>(8*i));
    return out;
}

struct Signature {
    uint64_t key{};
    unsigned denominator=1;
};

inline Signature normalize(Projection const& v,unsigned subset,Counts const& capacity,bool integrated) {
    Signature out;
    Projection labels{};
    std::array<uint8_t,26> prior{};
    while (subset) {
        unsigned j=std::countr_zero(subset);
        unsigned a=v[j]/width,s=v[j]%width,m=capacity[a];
        subset&=subset-1;
        unsigned d=0;
        if (integrated) {
            out.denominator*=m-prior[a]++;
        } else if (!prior[a]) {
            prior[a]=s+1;
            out.denominator*=m;
        } else {
            d=(s+m+1-prior[a])%m;
        }
        labels[j]=width*a+d;
    }
    out.key=pack(labels);
    return out;
}

struct Posterior {
    Histogram mass;
    double scale{};

    void add(Projection const& v,double w) {
        mass[pack(v)]+=w;
        scale+=w;
    }
};

inline double overlap(Posterior const& x,Posterior const& y,unsigned mask,Counts const& capacity,bool integrated) {
    Histogram left;
    left.reserve(std::min<size_t>(x.mass.size(),linkage::cells(26,std::popcount(mask))));
    for (auto const& [key,p]:x.mass) {
        auto stamp=normalize(unpack(key),mask,capacity,integrated);
        left[stamp.key]+=p/stamp.denominator;
    }
    double total=0;
    for (auto const& [key,p]:y.mass) {
        auto stamp=normalize(unpack(key),mask,capacity,integrated);
        auto entry=left.find(stamp.key);
        if (entry!=left.end()) total+=entry->second*p;
    }
    double chance=1;
    unsigned m=std::accumulate(capacity.begin(),capacity.end(),0u);
    for (int j=0;j<std::popcount(mask);++j) chance*=m-j;
    return total*chance/(x.scale*y.scale);
}

struct WheelDraw {
    std::array<std::vector<Slots>,width> cycles;
    std::unordered_map<uint32_t,std::vector<double>> cache;
    double noise;
    explicit WheelDraw(double e) : noise(e) {
        for (unsigned m=1;m<=limit;++m) cycles[m]=rotations(m);
    }

    Slots position(Wheels const& w,uint32_t state,double u) {
        auto const& d=w[state];
        auto const& ring=cycles[d.size];
        auto& prefix=cache[state];
        if (prefix.empty()) {
            prefix.reserve(ring.size());
            double ratio=1+d.size*(1-noise)/noise;
            double total=0;
            for (auto const& next:ring) {
                unsigned hits=0;
                for (unsigned j=0;j<d.seen;++j) hits+=d.count[j][next[j]];
                total+=std::pow(ratio,hits);
                prefix.push_back(total);
            }
        }
        size_t index=std::lower_bound(prefix.begin(),prefix.end(),prefix.back()*u)-prefix.begin();
        Slots out{};
        unsigned k=0;
        for (unsigned i=1;i<d.size;++i) {
            k=ring.at(index)[k];
            out[k]=i;
        }
        return out;
    }

    Projection sample(Wheels const& w,State const& s,Projection const& codes,Stream& rng) {
        Projection values{};
        std::array<bool,5> assigned{};
        for (unsigned i=0;i<5;++i) {
            if (assigned[i]) continue;
            unsigned a=s.key[codes[i]]/width;
            values[i]=a*width;
            Slots pos{};
            bool active=false;
            for (unsigned j=i+1;j<5;++j) if (a==s.key[codes[j]]/width) {
                if (!active) {
                    pos=position(w,s.nodes[a],rng.unit());
                    active=true;
                }
                auto m=w[s.nodes[a]].size;
                unsigned base=pos[s.key[codes[i]]%width];
                values[j]=a*width+(pos[s.key[codes[j]]%width]+m-base)%m;
                assigned[j]=true;
            }
        }
        return values;
    }
};

struct LinkEstimate {
    double weight{};
    Scores sampled{},integrated{};
};

class LinkSampler {
    Kernel kernel;
    Filter filter;
    double noise;
    Wheels wheels;
    WheelDraw draw;
    unsigned blocks;

    Posterior sample(Observation const& obs,std::string_view anchors,Stream& rng) {
        Projection codes{};
        if (anchors.size()!=5) throw std::invalid_argument("Five anchors required");
        for (unsigned j=0;j<5;++j) {
            auto ix=obs.labels.find(anchors[j]);
            if (ix==obs.labels.npos) throw std::invalid_argument("Missing anchor");
            codes[j]=ix;
        }
        Posterior result;
        std::vector<std::pair<Projection,double>> buffer;
        for (unsigned j=0;j<blocks;++j) {
            if (wheels.size()>40000) {
                wheels=Wheels(noise);
                draw.cache.clear();
            }
            buffer.clear();
            auto scores=filter.run(wheels,obs,rng.generator(),[&](auto const& s,double w){
                buffer.emplace_back(draw.sample(wheels,s,codes,rng),w);
            });
            double p=std::exp(scores.pair);
            for (auto const& [v,m]:buffer) result.add(v,m*p);
        }
        return result;
    }

public:
    LinkSampler(linkage::Model const& p,Counts const& m,double e,unsigned particles,unsigned batches)
        :kernel(p,m),filter(kernel,particles),noise(e),wheels(e),draw(e),blocks(batches) {}
    LinkSampler(LinkSampler const&)=delete;
    LinkSampler& operator=(LinkSampler const&)=delete;

    LinkEstimate compare(Pair const& data,std::string_view symbols,uint64_t seed) {
        Stream rng(seed);
        auto x=sample(Observation(data.x,""),symbols,rng);
        auto y=sample(Observation(data.y,""),symbols,rng);
        LinkEstimate result;
        result.weight=x.scale*y.scale/(double(blocks)*blocks);
        for (unsigned j=0;j<32;++j) {
            result.sampled[j]=overlap(x,y,j,kernel.sizes,false);
            if (noise==1) result.integrated[j]=overlap(x,y,j,kernel.sizes,true);
        }
        return result;
    }
};
}
