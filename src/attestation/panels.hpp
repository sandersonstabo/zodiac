#pragma once

#include "../rotation.hpp"
#include <algorithm>
#include <string>
#include <vector>

namespace attestation::panels {
using View=std::string_view;
using Bits=std::uint64_t;
using Letter=std::array<char,128>;

struct Texts {
    std::vector<std::string> words;
    std::vector<std::vector<Bits>> equal;
    size_t width=0;
    size_t count=0;

    void index() {
        if (words.empty()) return;
        width=words.front().size();
        count=(words.size()+63)/64;
        equal.assign(width*width,std::vector<Bits>(count));
        for (size_t i=0;i<words.size();++i) {
            auto const& w=words[i];
            if (w.size()!=width || !std::ranges::all_of(w,[](char c){return c>='A' && c<='Z';}))
                throw std::invalid_argument("Invalid source word");
            for (size_t s=0;s<width;++s)
                for (size_t t=s+1;t<width;++t)
                    if (w[s]==w[t]) equal[s*width+t][i/64]|=Bits(1)<<(i%64);
        }
    }

    void matches(View signs, auto report) const {
        if (!count) return;
        if (signs.size()!=width) throw std::invalid_argument("Source width differs from tape");
        std::array<size_t,128> index{};
        std::vector<Bits const*> selectors;
        for (size_t i=0;i<width;++i) {
            auto& j=index.at(static_cast<unsigned char>(signs[i]));
            if (j) selectors.push_back(equal[(j-1)*width+i].data());
            else j=i+1;
        }
        for (size_t q=0;q<count;++q) {
            Bits b=~Bits(0);
            for (auto f:selectors) b&=f[q];
            while (b) {
                auto i=q*64+std::countr_zero(b);
                if (i>=words.size()) break;
                report(i,words[i]);
                b&=b-1;
            }
        }
    }
};

enum class Edit { Same, Drop, Replace, Insert, Swap };

struct Entry {
    size_t word;
    Edit edit;
    unsigned site;
    char glyph;
    bool printed;
    bool projected;

    auto operator<=>(Entry const&) const = default;
};

struct Ledger {
    size_t functional=0;
    std::vector<Entry> entries;
};

inline std::string distinct(View signs) {
    std::string result;
    for (char c:signs)
        if (result.find(c)==View::npos) result+=c;
    return result;
}

inline void alternatives(std::string const& u,auto report) {
    report(Edit::Same,0,u);
    for (unsigned i=0;i<u.size();++i) {
        std::string changed=u;
        changed[i]='~';
        report(Edit::Replace,i+1,changed);
        report(Edit::Drop,i+1,changed.erase(i,1));
        if (i+1<u.size() && u[i]!=u[i+1]) {
            changed=u;
            std::swap(changed[i],changed[i+1]);
            report(Edit::Swap,i+1,changed);
        }
    }
    for (unsigned i=0;i<=u.size();++i) {
        std::string changed=u;
        report(Edit::Insert,i+1,changed.insert(i,1,'~'));
    }
}

inline unsigned trial(View x,View shortX,View v,Letter const& key) {
    std::array<std::string,26> groups;
    for (char c:v) {
        auto& g=groups[key[c]-'A'];
        if (g.find(c)==View::npos) g+=c;
    }
    unsigned mask=7;
    for (auto const& g:groups) {
        if (g.size()<2) continue;
        if (!rotations_fit(g,"",v)) return 0;
        if ((mask&2) && !rotations_fit(g,x,v)) mask &= ~2u;
        if ((mask&4) && !rotations_fit(g,shortX,v)) mask &= ~4u;
    }
    return mask;
}

struct Panel {
    std::array<Texts,3> pool;
    size_t width;

    explicit Panel(size_t size):width(size) {
        if (size<2 || size>1024) throw std::invalid_argument("Invalid panel width");
    }

    void add(std::string w) {
        pool.at(w.size()+1-width).words.push_back(std::move(w));
    }

    void index() {
        for (auto& g:pool) g.index();
    }

    Ledger evaluate(std::string const& x,std::string const& shortX,std::string const& u) const {
        if (u.size()!=width || !std::ranges::is_permutation(x,shortX))
            throw std::invalid_argument("Invalid projected tape");
        auto symbols=distinct(u+x);
        if (!std::ranges::all_of(symbols,[](unsigned char c){return c>32 && c<127 && c!='~' && c!='-';}))
            throw std::invalid_argument("Unsupported sign");
        symbols+='~';
        Ledger result;
        alternatives(u,[&](Edit edit,unsigned at,std::string const& v){
            bool blank=edit==Edit::Replace || edit==Edit::Insert;
            auto const& candidates=pool.at(v.size()+1-width);
            std::string text=v;
            candidates.matches(v,[&](size_t i,View w){
                Letter key{};
                for (size_t k=0;k<w.size();++k) key[v[k]]=w[k];
                auto emit=[&](char c){
                    ++result.functional;
                    auto n=trial(x,shortX,text,key);
                    if (n) result.entries.push_back({i,edit,at,c,bool(n&2),bool(n&4)});
                };
                if (!blank) {
                    emit('-');
                    return;
                }
                for (char c:symbols) {
                    if (edit==Edit::Replace && u[at-1]==c) continue;
                    char old=key[c];
                    if (old && old!=w[at-1]) continue;
                    key[c]=w[at-1];
                    text[at-1]=c;
                    emit(c);
                    key[c]=old;
                }
            });
        });
        return result;
    }
};
}
