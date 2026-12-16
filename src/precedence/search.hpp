#pragma once

#include "../turns/catalog.hpp"
#include "../surroundings/numbers.hpp"

namespace precedence {
using namespace turns;
using surroundings::numbers;

struct Layout {
    unsigned first,second,r,i;
    Key key;
};

constexpr std::string_view shared="E[AMz";

inline std::vector<Layout> layouts(std::string_view text, bool reversed) {
    std::vector<Layout> out;
    auto phrase=[&](unsigned index,std::string_view unit) {
        std::string word(numbers[index]);
        if (reversed) std::reverse(word.begin(),word.end());
        return word.append(unit);
    };
    for (unsigned a=0;a<numbers.size();++a) for (unsigned b=0;b<numbers.size();++b) {
        auto u=phrase(a,"RADIANS"),v=phrase(b,"INCHES");
        for (unsigned r=0;r+u.size()<=text.size();++r) for (unsigned i=0;i+v.size()<=text.size();++i) {
            if (r+u.size()>i && i+v.size()>r) continue;
            Key q{};
            if (!assign(q,text.substr(r,u.size()),u) || !assign(q,text.substr(i,v.size()),v)) continue;
            out.push_back({a,b,r+unsigned(numbers[a].size())+1,i+unsigned(numbers[b].size())+1,q});
        }
    }
    return out;
}

inline unsigned available(Key const& key) {
    unsigned letters=0;
    for (char c:key) if (c) letters|=surroundings::letter(c);
    unsigned repeats=0;
    for (char c:std::string_view("C9O")) repeats+=!key[c];
    return 26-repeats-1-std::popcount(letters);
}

struct Project {
    std::string_view x,y;
    Key base;
    std::array<uint8_t,128> bit{};
    std::array<std::array<uint8_t,256>,26> cache{};
    std::array<uint8_t,26> blank{};
    unsigned fixed=0;

    Project(std::string_view shortText,std::string_view longText,Key const& key)
        :x(shortText),y(longText),base(key) {
        unsigned value=1;
        for (char c:x) if (!bit[c]) {
            bit[c]=value;
            value*=2;
        }
        if (value!=256) throw std::invalid_argument("Wrong sign count");
        for (unsigned a=0;a<26;++a) {
            blank[a]=surroundings::fee("",surroundings::observed(y,base,'A'+a),5);
            fixed+=blank[a];
        }
    }

    unsigned cost(unsigned a,uint8_t group) {
        auto& memo=cache[a][group];
        if (!memo) {
            auto sub=base;
            for (char c:x) if (bit[c]&group) sub[c]='A'+a;
            memo=surroundings::fee(surroundings::observed(x,sub,'A'+a),
                                   surroundings::observed(y,sub,'A'+a),5)+1;
        }
        return memo-1;
    }

    unsigned minimum(Key const& shortKey) {
        std::array<uint8_t,26> groups{};
        uint32_t used=0;
        for (char c:std::string_view("AENz0KM[")) {
            unsigned a=shortKey[c]-'A';
            groups[a]|=bit[c];
            used|=1u<<a;
        }
        unsigned value=fixed;
        surroundings::each(used,[&](unsigned a) { value=value-blank[a]+cost(a,groups[a]); });
        return std::min(6u,value);
    }
};

struct Stats {
    std::array<std::array<uint64_t,7>,3> counts{};
};

template<class F>
Stats scan(Layout const& plan,std::vector<Anchor> const& bases,std::string const& x,
           std::string const& y,F const& visit) {
    auto const& p=plan.key;
    if (available(p)<8 || available(p)>26) throw std::logic_error("Cannot guarantee expansion");
    Stats stats;
    Project calc(x,y,p);
    unsigned lo=p['E']?p['E']:'A', hi=p['E']?p['E']:'Z';
    unsigned a=p['[']?p['[']:'A', b=p['[']?p['[']:'Z';
    for (unsigned j=0;j<bases.size();++j) {
        auto const& k=bases[j].key;
        if ((p['A'] && p['A']!=k['A']) || (p['M'] && p['M']!=k['M']) || (p['z'] && p['z']!=k['z'])) continue;
        auto key=k;
        for (unsigned m=lo;m<=hi;++m) for (unsigned n=a;n<=b;++n) {
            key['E']=m;
            key['[']=n;
            unsigned d=calc.minimum(key);
            ++stats.counts[bases[j].changes][d];
            visit(676*j+(m-'A')*26+n-'A',key,d);
        }
    }
    return stats;
}

inline Entries candidates(std::vector<uint8_t> const& cost,std::vector<Anchor> const& bases,
                          std::string const& x) {
    auto open=x.substr(0,3)+x.substr(6,4);
    Entries entries;
    for (unsigned j=0;j<cost.size();++j) if (cost[j]<7) {
        auto [key,d]=bases[j/676];
        key['E']='A'+j/26%26;
        key['[']='A'+j%26;
        std::string text;
        for (char c:open) text+=key[c];
        neighbors(text,2-d,[&](std::string const& s,unsigned extra) {
            entries.push_back((number(s)<<6)|((d+extra)<<4)|((d==0)<<3)|cost[j]);
        });
    }
    std::sort(entries.begin(),entries.end());
    return entries;
}
}
