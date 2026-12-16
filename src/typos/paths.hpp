#pragma once

#include "../surroundings/numbers.hpp"
#include <map>
#include <set>

namespace typos {
using turns::Key;
using turns::assign;
using surroundings::numbers;

enum class Op {none,substitute,insert,erase,swap};
enum Area : unsigned {unchanged=0,number=1,unit=2,across=4};

inline std::string_view label(Op action) {
    switch (action) {
        case Op::none: return "exact";
        case Op::substitute: return "substitute";
        case Op::insert: return "insert";
        case Op::erase: return "delete";
        case Op::swap: return "swap";
    }
    throw std::logic_error("Unknown operation");
}

inline std::string_view zone(unsigned bits) {
    switch (bits) {
        case unchanged: return "none";
        case number: return "number";
        case unit: return "unit";
        case number|unit: return "either";
        case across: return "cross";
    }
    throw std::logic_error("Unknown edit area");
}

template<class F>
void steps(std::string_view text,size_t boundary,F const& visit) {
    std::string copy(text);
    for (size_t i=0;i<=text.size();++i) {
        unsigned side=i<boundary?number:unit;
        copy.insert(i,1,'A');
        for (char c='A';c<='Z';++c) {
            copy[i]=c;
            visit(copy,Op::insert,i==boundary?number|unit:side);
        }
        copy.erase(i,1);
        if (i==text.size()) break;
        for (char c='A';c<='Z';++c) if (text[i]!=c) {
            copy[i]=c;
            visit(copy,Op::substitute,side);
        }
        copy.erase(i,1);
        visit(copy,Op::erase,side);
        copy.insert(i,1,text[i]);
        if (i+1<text.size() && text[i]!=text[i+1]) {
            std::swap(copy[i],copy[i+1]);
            visit(copy,Op::swap,i+1==boundary?unsigned(across):side);
            std::swap(copy[i],copy[i+1]);
        }
    }
}

struct Reading {
    std::string text;
    Key key;
    unsigned distance;
    std::set<std::pair<Op,Op>> paths;
};

inline std::vector<Reading> nearby(std::string_view signs,std::string_view target) {
    std::map<std::string,Reading> seen;
    auto examine=[&](std::string_view text,Op a,Op b) {
        if (text.size()!=signs.size()) return;
        Key k{};
        if (!assign(k,signs,text)) return;
        auto depth=unsigned(a!=Op::none)+unsigned(b!=Op::none);
        auto& current=seen[std::string(text)];
        if (current.paths.empty() || depth<current.distance) current={std::string(text),k,depth,{}};
        if (depth==current.distance) current.paths.emplace(a,b);
    };
    examine(target,Op::none,Op::none);
    steps(target,0,[&](std::string_view first,Op a,unsigned) {
        if (first.size()>signs.size()+1 || first.size()+1<signs.size()) return;
        examine(first,a,Op::none);
        steps(first,0,[&](std::string_view second,Op b,unsigned){examine(second,a,b);});
    });
    std::vector<Reading> sorted;
    for (auto& [text,reading]:seen) sorted.push_back(std::move(reading));
    return sorted;
}

struct Block {
    unsigned index;
    std::string text;
    Op action;
    unsigned areas;
};

inline std::vector<Block> blocks(std::string_view word,bool backward,bool expand) {
    std::vector<Block> values;
    for (unsigned n=0;n<numbers.size();++n) {
        std::string base(numbers[n]);
        if (backward) std::reverse(base.begin(),base.end());
        base+=word;
        values.push_back({n,base,Op::none,unchanged});
        if (!expand) continue;
        std::map<std::pair<Op,std::string>,unsigned> seen;
        steps(base,numbers[n].size(),[&](std::string const& text,Op op,unsigned side){
            seen[{op,text}]|=side;
        });
        for (auto const& [key,bits]:seen) values.push_back({n,key.second,key.first,bits});
    }
    return values;
}

inline std::string_view common="E[AMz";

inline uint32_t code(Key const& k) {
    uint32_t hash=0;
    for (char c:common) hash=hash*27+(k[c]?k[c]-'A'+1:0);
    return hash;
}

class Index {
    std::unordered_map<uint32_t,std::vector<unsigned>> index;
public:
    explicit Index(std::vector<Reading> const& readings) {
        for (unsigned i=0;i<readings.size();++i) {
            Key partial{};
            for (unsigned mask=0;mask<32;++mask) {
                for (unsigned j=0;j<5;++j)
                    partial[common[j]]=mask&(1u<<j)?readings[i].key[common[j]]:0;
                index[code(partial)].push_back(i);
            }
        }
    }

    std::vector<unsigned> const& lookup(Key const& k) const {
        static const std::vector<unsigned> none;
        auto pos=index.find(code(k));
        return pos==index.end()?none:pos->second;
    }
};

struct Placed {
    unsigned start;
    Block const* block;
    Key key;
    unsigned end() const {return start+block->text.size();}
};

inline std::vector<Placed> positions(std::string_view signs,std::vector<Block> const& values,bool changed) {
    std::vector<Placed> plans;
    for (auto const& value:values) if (changed==(value.action!=Op::none))
        for (unsigned j=0;j+value.text.size()<=signs.size();++j) {
            Key k{};
            if (assign(k,signs.substr(j,value.text.size()),value.text)) plans.push_back({j,&value,k});
        }
    return plans;
}

inline unsigned cost(std::string_view x,std::string_view y,Key const& k) {
    std::array<bool,26> occupied{};
    unsigned spare=26;
    for (char c:k) if (c && !occupied[c-'A']) {
        --spare;
        occupied[c-'A']=true;
    }
    unsigned missing=0;
    for (char c:std::string_view("9CO")) missing+=!k[c];
    if (spare<missing+1) throw std::logic_error("Check extensions separately");
    return surroundings::minimum(x,y,k,5);
}

template<class F>
void join(std::string_view x,std::string_view y,std::vector<Reading> const& readings,Index const& data,
          Placed const& a,Placed const& b,bool moveRight,F const& visit) {
    if (a.end()>b.start && b.end()>a.start) return;
    Key key=a.key;
    if (!assign(key,y.substr(b.start,b.block->text.size()),b.block->text)) return;
    for (auto i:data.lookup(key)) {
        auto merged=key;
        for (char c:x) merged[c]=readings[i].key[c];
        visit(i,moveRight?b:a,moveRight?a:b,cost(x,y,merged));
    }
}
}
