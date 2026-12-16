#pragma once

#include "marginal.hpp"
#include <map>

namespace emission {
using Tokens=std::vector<std::string>;
using RealTable=std::vector<double>;

inline Tokens vocabulary(std::filesystem::path const& input,unsigned limit) {
    std::map<std::string,unsigned> frequency;
    std::ifstream list(input/"cats.txt");
    std::string name,category;
    unsigned files=0;
    while (list>>name>>category) {
        if (++files%5==0) continue;
        std::ifstream words(input/name);
        std::string tok;
        while (words>>tok) {
            if (tok.rfind('/')!=3) continue;
            std::string token;
            language::append_letters(token,std::string_view(tok).substr(0,3));
            if (token.size()==3) ++frequency[token];
        }
        if (!words.eof()) throw std::runtime_error("Missing tagged text");
    }
    if (files!=500 || limit>frequency.size()) throw std::runtime_error("Not enough comparison data");
    Tokens tokens;
    for (auto const& [word,n]:frequency) tokens.push_back(word);
    std::stable_sort(tokens.begin(),tokens.end(),[&](auto const& a,auto const& b){
        return frequency.at(a)>frequency.at(b);
    });
    tokens.resize(limit);
    return tokens;
}

struct ContextMass {
    unsigned id;
    double mass;
};

class Bridge {
    linkage::Model const& language;
    Tokens words;
    unsigned n,size,columns;
    RealTable ending;

    ContextMass emit(ContextMass s,unsigned level,std::string_view letters) const {
        for (auto c:letters) {
            unsigned pos=s.id*n+c-'A';
            s.mass*=language.probabilities[std::min<unsigned>(++level,language.degree)][pos];
            s.id=pos%size;
        }
        return s;
    }

    std::vector<ContextMass> prefix(std::string_view cue) const {
        unsigned code=0;
        for (char c:cue) {
            if (c<'A' || c>='A'+n) throw std::invalid_argument("Invalid language context");
            code=(code*n+c-'A')%size;
        }
        std::vector<ContextMass> out;
        for (unsigned a=0;a<n;++a) for (unsigned b=0;b<n;++b) for (unsigned c=0;c<n;++c) {
            std::array<char,3> first{char('A'+a),char('A'+b),char('A'+c)};
            out.push_back(emit({code,1.},cue.size(),{first.data(),3}));
        }
        return out;
    }

    void advance(RealTable& a,RealTable& b) const {
        if (size==1) return;
        auto const& dense=language.probabilities.back();
        std::fill(b.begin(),b.end(),0.);
        for (unsigned j=0;j<size;++j) {
            if (a[j]==0) continue;
            auto dst=(j*n)%size;
            #pragma omp simd
            for (unsigned c=0;c<n;++c) b[dst+c]+=a[j]*dense[n*j+c];
        }
        a.swap(b);
    }

public:
    Bridge(linkage::Model const& p,Tokens dictionary)
        : language(p),words(std::move(dictionary)),n(p.base),size(linkage::cells(n,p.degree-1)),
          columns(words.size()),ending(size_t(size)*columns) {
        for (auto const& w:words) if (w.size()!=3 || std::ranges::any_of(w,[&](char c){return c<'A' || c>='A'+n;}))
            throw std::invalid_argument("Invalid trigram in query set");
        #pragma omp parallel for schedule(static)
        for (unsigned i=0;i<size;++i) for (unsigned c=0;c<columns;++c)
            ending[i*columns+c]=emit({i,1.},10,words[c]).mass;
    }

    RealTable prior(std::string_view cue) const {
        auto initial=prefix(cue);
        RealTable output(size_t(columns)*columns);
        #pragma omp parallel for schedule(static)
        for (unsigned j=0;j<columns;++j) {
            RealTable a(size),b(size);
            for (auto const& x:initial) {
                auto node=emit(x,cue.size()+3,words[j]);
                a[node.id]+=node.mass;
            }
            for (unsigned step=0;step<4;++step) advance(a,b);
            auto row=output.data()+j*columns;
            for (unsigned k=0;k<size;++k) {
                double mass=a[k];
                if (!mass) continue;
                auto weights=ending.data()+k*columns;
                #pragma omp simd
                for (unsigned i=0;i<columns;++i) row[i]+=mass*weights[i];
            }
        }
        return output;
    }
};

struct FixedPair {
    Assignment key{};
    Mask occupied{};
    explicit FixedPair(std::string_view first,std::string_view last) {
        if (first.size()!=3 || last.size()!=3) throw std::invalid_argument("Expected two trigrams");
        std::array<char,6> letters{last[1],last[0],first[0],first[1],last[2],first[2]};
        for (unsigned i=0;i<6;++i) {
            unsigned a=letters[i]-'A';
            occupied.at(a)|=1u<<i;
            key[i]=a;
        }
    }
};

struct Completions {
    std::array<Axis,26> weight{};
    double total{},sumSquares{},peak{};
    std::string best;

    Completions(FixedPair const& ab,Prior const& prior,WheelTable const& w) {
        if (w.count!=6) throw std::invalid_argument("Expected six fixed signs");
        double scale=prior.scale;
        for (unsigned c=0;c<w.base;++c)
            if (ab.occupied[c]) scale*=w.get(c,ab.occupied).probability[0];
        if (scale==0) return;
        Weights values;
        values.populate(prior,w,ab.occupied);
        for (unsigned i=0;i<w.base;++i) for (unsigned j=0;j<w.base;++j) {
            double v=scale*(i==j?values.w[3][i]:values.w[1][i]*values.w[2][j]);
            weight[i][j]=v;
            total+=v;
            sumSquares+=v*v;
            if (v>peak) {
                peak=v;
                best={char('A'+i),char('A'+j)};
            }
        }
    }
};
}
