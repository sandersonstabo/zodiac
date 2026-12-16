#pragma once

#include "merge.hpp"

namespace emission {
using Axis=std::array<double,26>;
using Assignment=std::array<unsigned,8>;
using Mask=std::array<unsigned,26>;
using Distances=std::array<std::array<double,4>,4>;

struct Anchors {
    std::string first,last;
};

struct Factor {
    double const* table;
    std::array<unsigned,8> stride{};
    unsigned marginal;
    unsigned offset{};
};

struct Prior {
    double scale=1.;
    std::array<Axis,3> variable{};
};

struct Factorization {
    std::string signs,core,loose,alphabet;
    unsigned base;
    Anchors anchors;
    std::vector<Factor> parts;

    Factorization(linkage::Model const& p,std::string s,std::string fixed,std::string free,
                  std::string_view cue={},Anchors query={"NOT","MAN"})
        :signs(std::move(s)),core(std::move(fixed)),loose(std::move(free)),alphabet(core+loose),base(p.base),
         anchors(std::move(query)) {
        if (alphabet.size()!=8 || Observation(alphabet,"").labels.size()!=8 ||
            (loose.size()!=2 && loose.size()!=3) || Observation(signs,"").labels.size()!=8)
            throw std::invalid_argument("Expected eight signs with two or three free");
        auto neighborhood=signs.size()==13 && signs.starts_with("AENz0K0M") && signs.ends_with("AM") &&
            std::ranges::is_permutation(std::string_view(signs).substr(8,3),std::string_view("0[N"));
        if (anchors.first.size()!=3 || anchors.last.size()!=3 || !core.starts_with("ANz0M") ||
            (core.size()==6 ? alphabet[5] : alphabet[6])!='K' || !neighborhood)
            throw std::invalid_argument("Incompatible Z13 query");
        for (unsigned j=0;j<signs.size();++j) {
            unsigned length=std::min<size_t>(j+1+cue.size(),p.degree);
            Factor f{p.probabilities[length].data(),{},3};
            unsigned step=1;
            for (unsigned k=0;k<length;++k) {
                if (k>j) {
                    unsigned c=cue[cue.size()+j-k]-'A';
                    if (c>=base) throw std::invalid_argument("Unexpected context letter");
                    f.offset+=c*step;
                    step*=base;
                    continue;
                }
                auto a=alphabet.find(signs[j-k]);
                if (a==alphabet.npos) throw std::invalid_argument("Unexpected sign");
                f.stride[a]+=step;
                if (a>=core.size()) {
                    if (f.marginal!=3 && f.marginal!=a-core.size())
                        throw std::invalid_argument("Language factor joins two free signs");
                    f.marginal=a-core.size();
                }
                step*=base;
            }
            parts.push_back(f);
        }
    }

    Prior evaluate(Assignment const& key) const {
        Prior result;
        for (unsigned j=0;j<loose.size();++j) result.variable[j].fill(1);
        for (auto const& part:parts) {
            unsigned offset=part.offset;
            for (unsigned j=0;j<core.size();++j) offset+=part.stride[j]*key[j];
            if (part.marginal==3) result.scale*=part.table[offset];
            else {
                auto delta=part.stride[core.size()+part.marginal];
                auto& row=result.variable[part.marginal];
                #pragma omp simd
                for (unsigned i=0;i<base;++i) row[i]*=part.table[offset+i*delta];
            }
        }
        return result;
    }

    Mask assign(size_t ix,Assignment& key) const {
        Mask used{};
        for (unsigned j=0;j<core.size();++j) {
            auto a=key[j]=ix%base;
            ix/=base;
            used[a]|=1u<<j;
        }
        return used;
    }
};

struct RowProfile {
    std::array<double,8> probability{};
};

struct WheelTable {
    std::array<std::array<RowProfile,64>,width> table{};
    Counts sizes;
    unsigned base,count;
    WheelTable(Factorization const& f,Counts capacity,double e,double single=0)
        :sizes(capacity),base(f.base),count(f.core.size()) {
        if (!(single>=0 && single<=1)) throw std::invalid_argument("Invalid probability of using one sign");
        for (unsigned m=1;m<=limit;++m) if (std::find(sizes.begin(),sizes.end(),m)!=sizes.end()) {
            for (unsigned mask=0;mask<256;++mask) {
                if (unsigned(std::popcount(mask))>m) continue;
                std::string path;
                for (char mark:f.signs) if (mask&(1u<<f.alphabet.find(mark))) path+=mark;
                History h;
                h.add(path);
                double p=Profile(m,h).likelihood(e);
                double restricted=mask==0 || std::has_single_bit(mask);
                table[m][mask%unsigned(1<<count)].probability[mask>>count]=(1-single)*p+single*restricted;
            }
            for (auto& item:table[m]) if (item.probability[0]>0)
                for (unsigned j=1;j<8;++j) item.probability[j]/=item.probability[0];
        }
        for (unsigned i=0;i<base;++i)
            if (!sizes[i] || sizes[i]>limit) throw std::invalid_argument("Invalid wheel table");
    }

    RowProfile const& get(unsigned c,Mask const& occupied) const {
        return table[sizes[c]][occupied[c]];
    }
};

struct Weights {
    std::array<Axis,8> w{};
    std::array<double,8> sum{};
    std::array<double,8> diagonal{};

    void populate(Prior const& p,WheelTable const& f,Mask const& used) {
        for (unsigned i=0;i<f.base;++i) {
            auto const& d=f.get(i,used).probability;
            double a=p.variable[0][i],b=p.variable[1][i],c=p.variable[2][i];
            w[1][i]=a*d[1];
            w[2][i]=b*d[2];
            w[3][i]=a*b*d[3];
            w[4][i]=c*d[4];
            w[5][i]=a*c*d[5];
            w[6][i]=b*c*d[6];
            w[7][i]=a*b*c*d[7];
        }
        auto n=f.count==5?7u:4u;
        for (unsigned j=1;j<n;++j) {
            double s=0;
            #pragma omp simd reduction(+:s)
            for (unsigned i=0;i<f.base;++i) s+=w[j][i];
            sum[j]=s;
        }
        if (f.count==5) for (unsigned a:{1u,2u,4u}) {
            unsigned b=a==1?2:1,c=7-a-b;
            double s=0;
            #pragma omp simd reduction(+:s)
            for (unsigned i=0;i<f.base;++i) s+=w[b][i]*w[c][i];
            diagonal[b+c]=s;
        }
    }

    template<unsigned A,unsigned B,unsigned C>
    double triple(unsigned n,double scale,Axis& values) const {
        double total=0;
        #pragma omp simd reduction(+:total)
        for (unsigned i=0;i<n;++i) {
            double b=sum[B]-w[B][i],c=sum[C]-w[C][i];
            double off=b*c-(diagonal[B+C]-w[B][i]*w[C][i]);
            double v=w[7][i]+w[A+B][i]*c+w[A+C][i]*b+w[A][i]*(sum[B+C]-w[B+C][i]+off);
            values[i]+=v*scale;
            total+=v;
        }
        return total*scale;
    }

    template<unsigned A,unsigned B>
    double pair(unsigned n,double scale,Axis& values) const {
        double total=0;
        #pragma omp simd reduction(+:total)
        for (unsigned i=0;i<n;++i) {
            double v=w[3][i]+w[A][i]*(sum[B]-w[B][i]);
            values[i]+=v*scale;
            total+=v;
        }
        return total*scale;
    }
};

struct Marginal {
    double mass{};
    std::array<Axis,8> scores{};
    std::array<std::array<double,26>,26> am{};
    Distances distance{};

    void add(Factorization const& f,WheelTable const& profile,Assignment const& key,Mask const& used,
             Prior const& factors) {
        double base=factors.scale;
        for (unsigned j=0;j<profile.count;++j) {
            unsigned c=key[j];
            if (unsigned(std::countr_zero(used[c]))==j) base*=profile.get(c,used).probability[0];
        }
        if (!base) return;
        Weights w;
        w.populate(factors,profile,used);
        double m,matched=0;
        unsigned target=f.anchors.first[2]-'A';
        if (profile.count==5) {
            m=w.triple<1,2,4>(f.base,base,scores[5]);
            Axis middle{};
            w.triple<2,1,4>(f.base,base,middle);
            for (unsigned i=0;i<f.base;++i) scores[6][i]+=middle[i];
            if (target<f.base) matched=middle[target];
            w.triple<4,1,2>(f.base,base,scores[7]);
        } else {
            m=w.pair<1,2>(f.base,base,scores[6]);
            if (key[5]==target) matched=m;
            w.pair<2,1>(f.base,base,scores[7]);
        }
        mass+=m;
        for (unsigned j=0;j<profile.count;++j) scores[j][key[j]]+=m;
        am[key[0]][key[4]]+=m;
        auto const& q=f.anchors;
        unsigned d=(key[2]+'A'!=q.first[0])+(key[3]+'A'!=q.first[1]);
        unsigned e=(key[1]+'A'!=q.last[0])+(key[0]+'A'!=q.last[1])+(key[4]+'A'!=q.last[2]);
        distance[d][e]+=matched;
        distance[d+1][e]+=m-matched;
    }

    void join(Marginal const& part) {
        mass+=part.mass;
        for (unsigned i=0;i<4;++i) for (unsigned j=0;j<4;++j) distance[i][j]+=part.distance[i][j];
        for (unsigned i=0;i<8;++i) for (unsigned j=0;j<26;++j) scores[i][j]+=part.scores[i][j];
        for (unsigned i=0;i<26;++i) for (unsigned j=0;j<26;++j) am[i][j]+=part.am[i][j];
    }
};

inline std::vector<Marginal> marginalize(Factorization const& f,std::vector<WheelTable> const& wheels) {
    if (f.signs.substr(10)!="NAM") throw std::invalid_argument("The last anchor requires signs N A M");
    size_t parts=f.base*f.base,inner=linkage::cells(f.base,f.core.size()-2);
    std::vector<std::vector<Marginal>> chunks(parts,std::vector<Marginal>(wheels.size()));
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<parts;++i) {
        for (size_t j=0;j<inner;++j) {
            Assignment key{};
            auto used=f.assign(inner*i+j,key);
            auto prior=f.evaluate(key);
            for (size_t t=0;t<wheels.size();++t) chunks[i][t].add(f,wheels[t],key,used,prior);
        }
    }
    std::vector<Marginal> answer(wheels.size());
    for (auto const& row:chunks) for (size_t j=0;j<row.size();++j) answer[j].join(row[j]);
    return answer;
}

inline std::vector<Marginal> sum(Factorization const& f,std::vector<Spec> const& settings) {
    std::vector<WheelTable> wheels;
    for (auto const& spec:settings) wheels.emplace_back(f,spec.capacity,spec.error);
    return marginalize(f,wheels);
}
}
