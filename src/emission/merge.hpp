#pragma once

#include "residual.hpp"
#include "insertion.hpp"
#include "restriction.hpp"
#include <optional>

namespace emission {
enum class Operation { integrated, reading, page, insertion };

struct Spec {
    std::string code;
    Counts capacity;
    double error;
    Operation method;
};

inline std::vector<Spec> comparison() {
    std::vector<Spec> choices;
    for (std::string code:{"z408","z340"}) {
        Settings s(code);
        choices.push_back({code,s.capacity,s.solved,Operation::reading});
        choices.push_back({code,s.capacity,1,Operation::integrated});
        choices.push_back({code,s.capacity,s.before,Operation::page});
    }
    return choices;
}

struct Single {
    Observation obs;
    Sequence page;
    Ranking rank;
    Single(std::string_view raw,routes::Order const& path,std::string_view common)
        :obs(in_order(raw,path),""),page(obs,path,{}),rank(obs,common) {}
};

class Merger {
    Kernel kernel;
    Filter filter;
    std::optional<Population<Partial>> adaptive;
    std::optional<Population<Restricted>> selected;
    std::optional<Restriction> restriction;
    Spec spec;
    Wheels wheels,uniform;
    WheelDraw draw;
    unsigned blocks;
    bool integrated;
    std::vector<ShortDraw> a;
    std::vector<LongDraw> b;

    template<class Store>
    double posterior(Single const& data,Stream& rng,bool shortSide,Store const& put) {
        double scale=0;
        std::optional<Insertion> insertion;
        if (adaptive) insertion.emplace(kernel,data.page,wheels);
        std::vector<std::pair<std::array<uint8_t,maxCells>,double>> temp;
        for (unsigned i=0;i<blocks;++i) {
            if (wheels.size()>24000 || draw.cache.size()>2000) {
                wheels=Wheels(spec.error);
                draw.cache.clear();
            }
            temp.clear();
            bool page=spec.method==Operation::page;
            auto trace=[&](State const& s,double w) {
                if (page) {
                    State original(wheels,spec.capacity,kernel.base);
                    w*=data.page.reweight(s,original,wheels,kernel);
                    temp.emplace_back(data.rank.positions(original,wheels,draw,rng,integrated),w);
                } else {
                    temp.emplace_back(data.rank.positions(s,wheels,draw,rng,integrated),w);
                }
            };
            auto result=[&](){
                if (shortSide && restriction)
                    return restriction->run(*selected,wheels,data.obs,true,rng.generator(),trace);
                if (insertion) return insertion->run(*adaptive,data.obs,rng.generator(),trace);
                return filter.run(page?uniform:wheels,data.obs,rng.generator(),trace);
            }();
            double p=std::exp(result.pair)/blocks;
            for (auto const& [key,w]:temp) {
                put(key,w*p);
                scale+=w*p;
            }
        }
        return scale;
    }

public:
    Merger(linkage::Model const& p,Spec config,unsigned particles,unsigned batches,double single=0)
        :kernel(p,config.capacity),filter(kernel,particles),spec(std::move(config)),
         wheels(spec.error),uniform(1),draw(spec.error),blocks(batches),
         integrated(spec.method==Operation::integrated) {
        if (!blocks) throw std::invalid_argument("Empty block count");
        if (spec.method==Operation::insertion) adaptive.emplace(particles);
        if (single!=0) {
            if (adaptive || spec.method==Operation::page) throw std::invalid_argument("Restriction needs reading order");
            selected.emplace(particles);
            restriction.emplace(kernel,spec.error,single);
        }
        if (integrated && spec.error!=1) throw std::invalid_argument("Only uniform selection can integrate slots");
        a.reserve(size_t(particles)*blocks);
        b.reserve(size_t(particles)*blocks);
    }
    Merger(Merger const&)=delete;
    Merger& operator=(Merger const&)=delete;

    Equality run(Single const& left,Single const& right,uint64_t seed) {
        a.clear();
        b.clear();
        auto u=left.rank.labels.size(),v=right.rank.labels.size();
        Stream rng(seed);
        auto px=posterior(left,rng,true,[&](auto const& key,double w){
            a.push_back(shortDraw(key,u,spec.capacity,w,integrated));
        });
        auto py=posterior(right,rng,false,[&](auto const& key,double w){
            b.push_back(longDraw(key,v,w,integrated));
        });
        return intersect(a,b,spec.capacity,u,v,px,py,integrated);
    }
};
}
