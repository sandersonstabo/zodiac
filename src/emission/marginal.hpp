#pragma once

#include "merge.hpp"

namespace emission {
using Axis=std::array<double,26>;
using Assignment=std::array<unsigned,8>;
using Mask=std::array<unsigned,26>;

struct Factor {
    double const* table;
    std::array<unsigned,8> stride{};
    unsigned marginal;
};

struct Prior {
    double scale=1.;
    std::array<Axis,3> variable{};
};

struct Factorization {
    std::string signs,core,loose,alphabet;
    unsigned base;
    std::vector<Factor> parts;

    Factorization(linkage::Model const& p,std::string s,std::string fixed,std::string free)
        :signs(std::move(s)),core(std::move(fixed)),loose(std::move(free)),alphabet(core+loose),base(p.base) {
        if (alphabet.size()!=8 || Observation(alphabet,"").labels.size()!=8 ||
            (loose.size()!=2 && loose.size()!=3) || Observation(signs,"").labels.size()!=8)
            throw std::invalid_argument("Expected eight signs with two or three free");
        for (unsigned j=0;j<signs.size();++j) {
            unsigned length=std::min(j+1,unsigned(p.degree));
            Factor f{p.probabilities[length].data(),{},3};
            unsigned step=1;
            for (unsigned k=0;k<length;++k) {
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
            unsigned offset=0;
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
    WheelTable(Factorization const& f,Counts capacity,double e)
        :sizes(capacity),base(f.base),count(f.core.size()) {
        for (unsigned m=1;m<=limit;++m) if (std::find(sizes.begin(),sizes.end(),m)!=sizes.end()) {
            for (unsigned mask=0;mask<256;++mask) {
                if (unsigned(std::popcount(mask))>m) continue;
                std::string path;
                for (char mark:f.signs) if (mask&(1u<<f.alphabet.find(mark))) path+=mark;
                History h;
                h.add(path);
                table[m][mask%unsigned(1<<count)].probability[mask>>count]=Profile(m,h).likelihood(e);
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
    double notMan{},endsMan{},hasNot{};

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
        double m;
        if (profile.count==5) {
            m=w.triple<1,2,4>(f.base,base,scores[5]);
            w.triple<2,1,4>(f.base,base,scores[6]);
            w.triple<4,1,2>(f.base,base,scores[7]);
        } else {
            m=w.pair<1,2>(f.base,base,scores[6]);
            w.pair<2,1>(f.base,base,scores[7]);
        }
        mass+=m;
        for (unsigned j=0;j<profile.count;++j) scores[j][key[j]]+=m;
        am[key[0]][key[4]]+=m;
        if (f.base==26 && f.core.starts_with("ANz0M")) {
            bool end=key[1]=='M'-'A' && key[0]==0 && key[4]=='N'-'A';
            if (end) endsMan+=m;
            if (key[2]=='N'-'A' && key[3]=='O'-'A') {
                double value=0;
                if (profile.count==5) {
                    Axis row{};
                    w.triple<2,1,4>(f.base,base,row);
                    value=row['T'-'A'];
                } else if (key[5]=='T'-'A') value=m;
                hasNot+=value;
                if (end) notMan+=value;
            }
        }
    }

    void join(Marginal const& part) {
        mass+=part.mass;
        notMan+=part.notMan;
        hasNot+=part.hasNot;
        endsMan+=part.endsMan;
        for (unsigned i=0;i<8;++i) for (unsigned j=0;j<26;++j) scores[i][j]+=part.scores[i][j];
        for (unsigned i=0;i<26;++i) for (unsigned j=0;j<26;++j) am[i][j]+=part.am[i][j];
    }
};

inline std::vector<Marginal> sum(Factorization const& f,std::vector<Spec> const& settings) {
    std::vector<WheelTable> wheels;
    for (auto const& spec:settings) wheels.emplace_back(f,spec.capacity,spec.error);
    size_t parts=f.base*f.base,inner=linkage::cells(f.base,f.core.size()-2);
    std::vector<std::vector<Marginal>> chunks(parts,std::vector<Marginal>(settings.size()));
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<parts;++i) {
        for (size_t j=0;j<inner;++j) {
            Assignment key{};
            auto used=f.assign(inner*i+j,key);
            auto prior=f.evaluate(key);
            for (size_t t=0;t<wheels.size();++t) chunks[i][t].add(f,wheels[t],key,used,prior);
        }
    }
    std::vector<Marginal> answer(settings.size());
    for (auto const& row:chunks) for (size_t j=0;j<row.size();++j) answer[j].join(row[j]);
    return answer;
}
}
