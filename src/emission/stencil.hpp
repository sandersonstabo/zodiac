#pragma once

#include "filter.hpp"

namespace emission {
struct ReadingChoice {
    std::string text;
    std::string linked;
    double prior;
};

inline double languageWeight(linkage::Model const& model,std::string_view text) {
    unsigned context=0,modulus=linkage::cells(model.base,model.degree-1);
    double weight=1;
    for (unsigned i=0;i<text.size();++i) {
        unsigned a=text[i]-'A';
        if (a>=unsigned(model.base)) throw std::invalid_argument("Letter outside language alphabet");
        weight*=model.probabilities[std::min(unsigned(model.degree),i+1)][context*model.base+a];
        context=(context*model.base+a)%modulus;
    }
    return weight;
}

inline std::vector<ReadingChoice> singleRepairs(linkage::Model const& model) {
    std::vector<ReadingChoice> readings;
    readings.reserve(15960);
    for (char change='A';change<='Z';++change) {
        if (std::string_view("NOMAT").find(change)!=std::string_view::npos) continue;
        for (char e='A';e<='Z';++e) {
            if (e==change || std::string_view("NOMAT").find(e)!=std::string_view::npos) continue;
            for (char h='A';h<='Z';++h) {
                if (h==change || h==e || std::string_view("NOMAT").find(h)!=std::string_view::npos) continue;
                for (bool front:{false,true}) {
                    char a=front?change:'N',b=front?'N':change;
                    std::string text{'A',e,'M',a,'O','T','O',b,'O',h,'M','A',b};
                    readings.push_back({text,{h,'A',b,e,a},languageWeight(model,text)});
                }
            }
        }
    }
    return readings;
}

struct Branch {
    std::array<unsigned,26> child{};
    std::array<double,26> chance{};
    double weight=0;
    int leaf=-1;
};

struct Tagged : State {
    unsigned branch=0;
    using State::State;
};

struct Stencil {
    std::array<bool,maxCells> required{};
    std::array<bool,26> hidden{};
    std::vector<Branch> tree;
    double prior=0;
    unsigned links;

    Stencil(Counts const& sizes,std::vector<ReadingChoice> const& candidates,
            std::vector<unsigned> const& positions,std::string_view absent)
        :tree(1),links(positions.size()) {
        if (positions.empty() || candidates.empty() || !std::is_sorted(positions.begin(),positions.end()))
            throw std::invalid_argument("Incomplete stencil");
        for (auto i:positions)
            if (std::exchange(required.at(i),true)) throw std::invalid_argument("Duplicate position");
        for (auto c:absent)
            if (!sizes.at(c-'A') || std::exchange(hidden.at(c-'A'),true))
                throw std::invalid_argument("Invalid reserved letter");
        for (unsigned i=0;i<candidates.size();++i) {
            auto const& r=candidates[i];
            if (r.linked.size()!=links || !(r.prior>0)) throw std::invalid_argument("Invalid reading");
            auto used=hidden;
            double w=r.prior;
            for (char c:r.linked) {
                unsigned a=c-'A';
                if (std::exchange(used.at(a),true) || sizes[a]==0) throw std::invalid_argument("Invalid shared letter");
                w/=sizes[a];
            }
            prior+=r.prior;
            unsigned node=0;
            tree[node].weight+=w;
            for (char c:r.linked) {
                unsigned a=c-'A';
                if (!tree[node].child[a]) {
                    tree[node].child[a]=tree.size();
                    tree.emplace_back();
                }
                node=tree[node].child[a];
                tree[node].weight+=w;
            }
            if (std::exchange(tree[node].leaf,int(i))!=-1)
                throw std::invalid_argument("Ambiguous shared letters");
        }
        for (auto& node:tree) {
            for (unsigned i=0;i<26;++i)
                if (auto id=node.child[i]) node.chance[i]=tree[id].weight/node.weight;
        }
    }

    double scale() const { return tree.front().weight/prior; }

    double adjust(Tagged const& s,Distribution const& node,unsigned pos,unsigned a) const {
        if (required[pos]) return tree[s.branch].chance[a];
        if (!hidden[a]) return 1;
        unsigned left=node.size-node.seen;
        return left>1?double(left-1)/left:0;
    }

    double advance(Tagged& s,Wheels& wheels,Kernel const& kernel,Cell cell,unsigned pos,Stream& rng) const {
        if (!cell.first) return kernel.advance(s,wheels,cell,pos,rng);
        auto p=kernel.row(s,pos);
        double total=0,choices[26];
        for (unsigned j=0;j<kernel.base;++j) {
            auto const& node=wheels[s.nodes[j]];
            choices[j]=p[j]*node.fresh*adjust(s,node,pos,j);
            total+=choices[j];
        }
        if (!(total>0)) return 0;
        double pick=total*rng.unit();
        unsigned a=0;
        for (unsigned j=0;j<kernel.base;++j) {
            if (choices[j]>0) a=j;
            if ((pick-=choices[j])<0) break;
        }
        if (required[pos]) s.branch=tree[s.branch].child[a];
        unsigned ordinal=wheels[s.nodes[a]].seen;
        s.key[cell.id]=a*width+ordinal;
        s.nodes[a]=wheels.step(s.nodes[a],ordinal);
        s.context=(s.context*kernel.base+a)%kernel.modulus;
        return total;
    }

    template<class Project>
    EstimatePair run(Kernel const& kernel,Population<Tagged>& particles,Wheels& wheels,
                     Observation const& y,uint64_t seed,Project const& project) const {
        if (y.boundary!=y.path.size()) throw std::invalid_argument("Expected the second message alone");
        for (unsigned i=0;i<maxCells;++i)
            if (required[i] && (i>=y.path.size() || !y.path[i].first))
                throw std::invalid_argument("Each shared position must be a first use");
        return particles.sample(Tagged(wheels,kernel.sizes,kernel.base),y,seed,
            [&](Tagged& s,Cell c,unsigned pos,Stream& rng){return advance(s,wheels,kernel,c,pos,rng);},
            [](Tagged&){},[&](Tagged const& s,double weight){project(tree[s.branch].leaf,weight,s);});
    }
};
}
