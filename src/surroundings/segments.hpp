#pragma once

#include "layouts.hpp"
#include <span>

namespace surroundings {
using Run=std::span<Bits const>;
using Id=uint32_t;
using Segments=std::array<Id,3>;

class Registry {
    struct Segment {
        Id offset;
        Id length;
        Id prefix;
        Id suffix;
        uint64_t hash;
    };

    std::vector<Segment> labels{{}};
    std::vector<Bits> letters;
    std::vector<Id> table=std::vector<Id>(1024);
    std::array<std::vector<Id>,20> lengths;

    static uint64_t mix(Run m) {
        uint64_t h=m.size()+0x517cc1b727220a95ull;
        for (auto x:m) h=(h^x)*0x9e3779b97f4a7c15ull;
        return h^(h>>32);
    }

    void grow() {
        table.assign(table.size()*2,0);
        for (Id i=1;i<labels.size();++i) {
            size_t at=labels[i].hash&(table.size()-1);
            while (table[at]) at=(at+1)&(table.size()-1);
            table[at]=i;
        }
    }

public:
    size_t size() const {return labels.size();}
    Run operator[](Id id) const {
        auto const& record=labels[id];
        return Run(letters).subspan(record.offset,record.length);
    }
    auto const& width(size_t n) const {return lengths.at(n);}
    Id prefix(Id id) const {return labels[id].prefix;}
    Id suffix(Id id) const {return labels[id].suffix;}

    Id label(Run m) {
        if (m.empty()) return 0;
        if (labels.size()*3>=table.size()*2) grow();
        auto hash=mix(m);
        size_t at=hash&(table.size()-1);
        while (auto id=table[at]) {
            if (labels[id].hash==hash && std::ranges::equal((*this)[id],m)) return id;
            at=(at+1)&(table.size()-1);
        }
        if (letters.size()+m.size()>UINT32_MAX || labels.size()>=UINT32_MAX)
            throw std::length_error("Too many segments");
        Id id=labels.size();
        table[at]=id;
        labels.push_back({Id(letters.size()),Id(m.size()),0,0,hash});
        lengths.at(m.size()).push_back(id);
        letters.insert(letters.end(),m.begin(),m.end());
        return id;
    }

    Segments split(Cells const& c,Parts const& parts) {
        auto rest=Run(c);
        Segments ids{};
        for (size_t i=0;i<3;++i) {
            ids[i]=label(rest.first(parts[i]));
            rest=rest.subspan(parts[i]);
        }
        return ids;
    }

    void close() {
        for (Id i=1;i<labels.size();++i) {
            auto run=(*this)[i];
            if (run.size()<2) continue;
            Cells copy{};
            std::copy(run.begin(),run.end(),copy.begin());
            Run local=Run(copy).first(run.size());
            auto left=label(local.first(local.size()-1));
            auto right=label(local.subspan(1));
            labels[i].prefix=left;
            labels[i].suffix=right;
        }
    }
};

struct Window {
    size_t start,end;
    Size volume;
};

struct Record {
    Window ordinary,reduced;
};

struct Batch {
    Registry registry;
    std::vector<Segments> boxes;
    std::vector<Record> cases;

    template<class F>
    Window collect(Layout const& p,F const& produce) {
        Window result{boxes.size(),0,0};
        produce([&](Cells const& grid) {
            boxes.push_back(registry.split(grid,p.widths));
            result.volume+=size(grid);
        });
        result.end=boxes.size();
        return result;
    }

    void add(Sample const& s) {
        auto const& p=s.plan;
        auto free=collect(p,[&](auto const& visit){ordinary(p,visit);});
        auto constrained=collect(p,[&](auto const& visit){
            if (s.skip<=4) Partition(p,4).enumerate(visit);
        });
        if (free.volume!=p.unconstrained() || constrained.volume>free.volume ||
            bool(constrained.volume)!=(s.skip<=4)) throw std::logic_error("Invalid counts");
        cases.push_back({free,constrained});
    }
};
}
