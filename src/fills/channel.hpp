#pragma once

#include "../spacing/lexicon.hpp"
#include <cmath>

namespace fills {
enum Boundary : unsigned { Fragment, Phrase };
enum Operation : unsigned { Literal, Replace, Omit, Add, Swap, Count };

struct Dual {
    double fragment{}, phrase{};

    Dual& operator+=(Dual rhs) {
        fragment += rhs.fragment;
        phrase += rhs.phrase;
        return *this;
    }

    Dual operator*(Dual rhs) const {
        return {fragment*rhs.fragment,phrase*rhs.phrase};
    }

    Dual operator*(double factor) const {
        return {fragment*factor,phrase*factor};
    }

    double operator[](Boundary b) const {
        return b==Fragment ? fragment : phrase;
    }
};

using Values = std::array<Dual,Count>;

class Lexicon {
    struct Node {
        std::array<uint32_t,26> child{};
        uint32_t outgoing{};
        std::array<double,4> weight{};
    };

    std::vector<Node> tree{Node{}};
    size_t n;
    double mean{};
    std::array<double,spacing::maximum+2> normalization{}, lengths{};

    uint32_t advance(uint32_t p, unsigned c) {
        if (!tree[p].child[c]) {
            if (tree.size() >= UINT32_MAX) throw std::overflow_error("Too many prefixes");
            tree[p].outgoing |= 1u << c;
            tree[p].child[c] = static_cast<uint32_t>(tree.size());
            tree.emplace_back();
        }
        return tree[p].child[c];
    }

    void record(std::string const& word, double f) {
        if (word.empty() || !std::ranges::all_of(word,spacing::capital))
            throw std::invalid_argument("Invalid word form");
        const size_t m=word.size();
        mean+=f*m;
        if (m<=n+1) lengths[m]+=f;
        for (size_t i=0;i<m;++i) {
            uint32_t node=0;
            for (size_t j=i;j<std::min(m,i+n+1);++j) {
                node=advance(node,word[j]-'A');
                auto& w=tree[node].weight;
                bool start=!i, finish=j+1==m;
                if (start && finish) w[0]+=f;
                if (finish) w[1]+=f;
                if (start) w[2]+=f;
                if (j+1-i>=n-1) w[3]+=f;
            }
        }
    }

    Dual weight(uint32_t id, size_t i, size_t j) const {
        const auto& w=tree[id].weight;
        return {w[unsigned(!i)+2*unsigned(j==n)],w[0]};
    }

    Dual exact(std::string_view text) const {
        std::array<Dual,spacing::maximum+1> dp{};
        dp[0]={1,1};
        for (size_t i=0;i<n;++i) {
            uint32_t id=0;
            for (size_t j=i;j<n;++j) {
                id=tree[id].child[text[j]-'A'];
                if (!id) break;
                dp[j+1]+=dp[i]*weight(id,i,j+1);
            }
        }
        return dp[n];
    }

public:
    explicit Lexicon(size_t width, spacing::Frequencies const& entries) : n(width) {
        if (n<2 || n>spacing::maximum) throw std::invalid_argument("Unsupported width");
        blend(entries,1);
    }

    void blend(spacing::Frequencies const& entries, double share) {
        double total=0;
        for (auto const& [_,count]:entries) total+=count;
        if (total<=0 || !(0<share && share<=1)) throw std::invalid_argument("Invalid token mixture");
        for (auto& node:tree) for (auto& w:node.weight) w*=1-share;
        for (auto& p:lengths) p*=1-share;
        mean*=1-share;
        std::vector<std::string_view> words;
        words.reserve(entries.size());
        for (auto const& [word,_]:entries) words.push_back(word);
        std::ranges::sort(words);
        for (auto word:words) {
            auto const& [text,count]=*entries.find(std::string(word));
            record(text,count*(share/total));
        }
        normalization.fill(0);
        normalization[0]=1;
        for (size_t i=1;i<=n+1;++i)
            for (size_t j=1;j<=i;++j)
                normalization[i]+=lengths[j]*normalization[i-j];
        for (size_t i=n-1;i<=n+1;++i)
            if (normalization[i]<=0) throw std::invalid_argument("Impossible word boundary");
    }

    Values score(std::string text) const {
        if (text.size()!=n || !std::ranges::all_of(text,spacing::capital))
            throw std::invalid_argument("Invalid signal");
        std::array<Values,spacing::maximum+1> dp{};
        dp[0][Literal]={1,1};
        double complete=0;
        for (size_t i=0;i<=n;++i) {
            auto start=dp[i][Literal];
            if (i==n) start.fragment=complete;
            auto follow=[&](uint32_t id,size_t j,Operation op) {
                for (;;) {
                    dp[j][op]+=start*weight(id,i,j);
                    if (j==n || !(id=tree[id].child[text[j]-'A'])) return;
                    ++j;
                }
            };
            uint32_t id=0;
            for (size_t k=i;;++k) {
                unsigned next=k<n ? unsigned(text[k]-'A') : 26;
                if (k<n && (k>i || !i)) follow(id,k+1,Add);
                for (uint32_t bits=tree[id].outgoing;bits;bits&=bits-1) {
                    unsigned c=std::countr_zero(bits);
                    uint32_t t=tree[id].child[c];
                    follow(t,k,Omit);
                    if (next<26 && next!=c) follow(t,k+1,Replace);
                }
                if (k==n || !(id=tree[id].child[next])) break;
                Dual factor=weight(id,i,k+1);
                if (k+1==n) complete+=start.fragment*tree[id].weight[unsigned(!i)];
                for (unsigned q=Literal;q<Swap;++q) {
                    auto w=factor;
                    if (!i && q==Omit) w.fragment=tree[id].weight[2*unsigned(k+1==n)];
                    dp[k+1][q]+=dp[i][q]*w;
                }
            }
        }
        auto result=dp[n];
        for (size_t i=1;i<n;++i) {
            std::swap(text[i-1],text[i]);
            result[Swap]+=exact(text);
            std::swap(text[i-1],text[i]);
        }
        result[Replace]=result[Replace]*(1./(25*n));
        result[Omit]=result[Omit]*(1./(n+1));
        result[Add]=result[Add]*(1./(26*n));
        result[Swap]=result[Swap]*(1./(n-1));
        for (unsigned q=0;q<Count;++q) {
            const size_t width=n+(q==Omit)-(q==Add);
            result[q]=result[q]*Dual{1./mean,1./normalization[width]};
        }
        return result;
    }
};
}
