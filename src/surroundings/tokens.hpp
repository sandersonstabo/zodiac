#pragma once

#include "distribution.hpp"

namespace surroundings {
struct Frequency {
    uint64_t exact{},changed{};

    bool operator==(Frequency const&) const = default;
};

class Inventory {
    using Map=std::unordered_map<Bits,std::vector<uint64_t>>;
    std::vector<Map> positions;
    std::vector<uint64_t> counts;
    std::vector<uint64_t> universe;
    std::vector<uint64_t> totals;
    size_t blocks;

    void prepare(size_t i,Bits mask) {
        auto& map=positions[i];
        auto [it,added]=map.try_emplace(mask);
        if (!added) return;
        auto& result=it->second;
        auto invert=std::popcount(mask)>13;
        result.resize(blocks);
        if (invert) result=universe;
        each(invert?alphabet^mask:mask,[&](unsigned c) {
            auto const& bits=map.at(Bits{1}<<c);
            for (size_t w=0;w<blocks;++w) result[w]^=bits[w];
        });
    }

    uint64_t sum(size_t w,uint64_t hits) const {
        if (!hits) return 0;
        if (hits==universe[w]) return totals[w];
        uint64_t total=0;
        if (std::popcount(hits)>32) {
            auto rest=universe[w]^hits;
            for (;rest;rest&=rest-1) total+=counts[w*64+std::countr_zero(rest)];
            return totals[w]-total;
        }
        for (;hits;hits&=hits-1) total+=counts[w*64+std::countr_zero(hits)];
        return total;
    }

public:
    Inventory(Sources const& sources,unsigned n) : positions(n) {
        auto const& words=sources.words.at(n);
        blocks=(words.size()+63)/64;
        universe.resize(blocks);
        totals.resize(blocks);
        for (auto& map:positions)
            for (unsigned c=0;c<26;++c) map[Bits{1}<<c].resize(blocks);
        for (size_t id=0;id<words.size();++id) {
            auto const& [word,count]=words[id];
            counts.push_back(count);
            auto w=id/64;
            uint64_t bit=uint64_t{1}<<(id%64);
            universe[w]|=bit;
            totals[w]+=count;
            for (unsigned i=0;i<n;++i) positions[i].at(letter(word[i]))[w]|=bit;
        }
    }

    void prepare(Registry const& registry) {
        for (Id id:registry.width(positions.size())) {
            auto run=registry[id];
            for (size_t i=0;i<run.size();++i) prepare(i,run[i]);
        }
    }

    Frequency measure(Run run) const {
        struct Group {
            uint64_t const* bits;
            unsigned width;
        };
        std::array<Group,19> options;
        unsigned count=0,all=0;
        for (size_t i=0;i<run.size();++i) {
            auto n=unsigned(std::popcount(run[i]));
            all+=n-1;
            if (run[i]==alphabet) continue;
            unsigned j=count++;
            while (j && options[j-1].width>n) {
                options[j]=options[j-1];
                --j;
            }
            options[j]={positions[i].at(run[i]).data(),n};
        }
        Frequency value{};
        for (size_t w=0;w<blocks;++w) {
            auto perfect=universe[w];
            uint64_t one=0;
            for (unsigned j=0;j<count;++j) {
                auto ok=options[j].bits[w];
                one=(one&ok)|(perfect&~ok);
                perfect&=ok;
                if (!(one|perfect)) break;
            }
            value.exact+=sum(w,perfect);
            if (!one) continue;
            unsigned first=options[0].width;
            if (first==options[count-1].width) value.changed+=first*sum(w,one);
            else {
                for (unsigned j=0;j<count && one;) {
                    auto width=options[j].width;
                    auto before=one;
                    do one&=options[j++].bits[w]; while (j<count && options[j].width==width);
                    value.changed+=width*sum(w,before^one);
                }
            }
        }
        value.changed+=value.exact*all;
        return value;
    }
};

class Distribution {
    Sources const& source;
    std::vector<Weight> text;

public:
    explicit Distribution(Sources const& model) : source(model) {}

    void evaluate(Registry const& registry) {
        text.resize(registry.size());
        std::vector<Weight> word(registry.size());
        text[0]=Weight::unit();
        for (unsigned n=1;n<=19;++n) {
            auto const& ids=registry.width(n);
            if (ids.empty()) continue;
            Inventory index(source,n);
            index.prepare(registry);
            #pragma omp parallel for schedule(dynamic,128)
            for (size_t i=0;i<ids.size();++i) {
                auto id=ids[i];
                auto [exact,edited]=index.measure(registry[id]);
                auto p=source.mass(exact,edited);
                word[id]=p;
                auto left=registry.prefix(id);
                std::array<Id,19> prefixes{};
                for (unsigned k=n-1;k>0;--k) {
                    prefixes[k]=left;
                    left=registry.prefix(left);
                }
                auto suffix=id;
                for (unsigned k=1;k<n;++k) {
                    suffix=registry.suffix(suffix);
                    p.add(word[prefixes[k]]*text[suffix]);
                }
                text[id]=p;
            }
        }
        for (size_t id=1;id<text.size();++id) text[id]=text[id].normalized(source.norm[registry[id].size()]);
    }

    Weight segment(Id id) const {return text.at(id);}

    Weight sum(Batch const& batch,Window const& range) const {
        Weight total{};
        for (size_t i=range.start;i<range.end;++i) {
            auto [l,m,r]=batch.boxes[i];
            total.add(text[l]*text[m]*text[r]);
        }
        return total;
    }
};
}
