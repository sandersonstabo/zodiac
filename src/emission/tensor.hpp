#pragma once

#include "stencil.hpp"
#include <bit>

namespace emission {
using Shared=std::array<unsigned,5>;
using Availability=std::array<double,32>;

inline Availability allSlots(unsigned base) {
    Availability p{};
    std::fill_n(p.begin(),base,1.);
    return p;
}

inline unsigned radix(unsigned base,unsigned a,unsigned b,unsigned c,unsigned d) {
    return ((a*base+b)*base+c)*base+d;
}

inline size_t number(unsigned base,Shared const& signs) {
    auto [h,a,m,e,z]=signs;
    return radix(base,h,a,m,e)*base+z;
}

inline Shared decode(unsigned base,unsigned code) {
    Shared signs;
    for (unsigned i=5;i--;) {
        signs[i]=code%base;
        code/=base;
    }
    return signs;
}

enum class Tail {printed,exchanged};

struct LetterTensor {
    static constexpr unsigned stride=32;
    unsigned base,volume;
    Tail tail;
    std::vector<double> opening,bridge,center,ending;

    explicit LetterTensor(linkage::Model const& p,Tail order=Tail::printed)
        : base(p.base),volume(linkage::cells(base,4)*stride),tail(order),
          opening(volume),bridge(volume),center(volume),ending(volume) {
        if (base<8) throw std::invalid_argument("Eight letters required for a simple key");
        unsigned modulus=linkage::cells(base,p.degree);
        auto const* row=p.probabilities[p.degree].data();
        auto word=[&](unsigned a,unsigned b,unsigned c,unsigned d,unsigned e) {
            return row[(radix(base,a,b,c,d)*base+e)%modulus];
        };
        auto first=[&](unsigned a,unsigned e,unsigned n,unsigned z,unsigned o) {
            unsigned prefix=0;
            double result=1;
            std::array<unsigned,5> text{a,e,n,z,o};
            for (unsigned j=0;j<5;++j) {
                prefix=(base*prefix+text[j])%modulus;
                result*=p.probabilities[std::min(j+1,unsigned(p.degree))][prefix];
            }
            return result;
        };
        #pragma omp parallel for
        for (unsigned i=0;i<base;++i) for (unsigned j=0;j<base;++j)
            for (unsigned k=0;k<base;++k) for (unsigned l=0;l<base;++l) {
                unsigned offset=radix(base,i,j,k,l)*stride;
                for (unsigned t=0;t<base;++t) {
                    opening[offset+t]=first(k,i,t,j,l);
                    bridge[offset+t]=(k==l || k==t || l==t)?0:word(i,l,j,k,t)*word(l,j,k,t,k);
                    if (tail==Tail::printed) {
                        center[offset+t]=word(i,l,t,l,j)*word(l,t,l,j,l)*word(t,l,j,l,k);
                        ending[offset+t]=word(l,i,l,j,t)*word(i,l,j,t,k)*word(l,j,t,k,i);
                    } else {
                        center[offset+t]=word(i,k,t,k,j)*word(k,t,k,j,k)*word(t,k,j,k,l);
                        ending[offset+t]=word(l,i,l,t,j)*word(i,l,t,j,k)*word(l,t,j,k,i);
                    }
                }
            }
    }

    double const* centerRow(unsigned z,unsigned m,unsigned h,unsigned o,unsigned n) const {
        auto offset=tail==Tail::printed?radix(base,z,m,h,o):radix(base,z,m,o,n);
        return center.data()+offset*stride;
    }

    template<Tail order>
    double integral(Shared const& shared,Availability weights) const {
        auto [h,a,m,e,z]=shared;
        for (auto i:shared) {
            if (weights[i]<0) return 0;
            weights[i]=-1;
        }
        for (auto i:shared) weights[i]=0;
        auto const* start=opening.data()+radix(base,e,z,a,0)*stride;
        auto const* stop=ending.data()+radix(base,m,h,a,0)*stride;
        auto const* mid=center.data()+radix(base,z,m,order==Tail::printed?h:0,0)*stride;
        auto const* matrix=bridge.data()+radix(base,e,z,0,0)*stride;
        double result=0;
        for (unsigned o=0;o<base;++o) {
            if (weights[o]==0) continue;
            alignas(64) double right[stride];
            unsigned t=o*stride;
            if constexpr (order==Tail::printed) {
                #pragma omp simd
                for (unsigned k=0;k<stride;++k) right[k]=weights[k]*mid[t+k];
            }
            auto const* block=matrix+t*base;
            double sum=0;
            for (unsigned n=0;n<base;++n) {
                if (weights[n]==0) continue;
                double dot=0;
                auto const* row=block+n*stride;
                if constexpr (order==Tail::printed) {
                    #pragma omp simd reduction(+:dot)
                    for (unsigned k=0;k<stride;++k) dot+=right[k]*row[k];
                } else {
                    auto const* rightRow=mid+t*base+n*stride;
                    #pragma omp simd reduction(+:dot)
                    for (unsigned k=0;k<stride;++k) dot+=weights[k]*rightRow[k]*row[k];
                }
                sum+=weights[n]*start[t+n]*stop[t+n]*dot;
            }
            result+=weights[o]*sum;
        }
        return result;
    }

    double integrate(Shared const& shared,Availability weights) const {
        return tail==Tail::printed?integral<Tail::printed>(shared,weights):integral<Tail::exchanged>(shared,weights);
    }

    std::vector<double> table() const {
        std::vector<double> output(linkage::cells(base,5));
        auto weights=allSlots(base);
        #pragma omp parallel for schedule(dynamic,1)
        for (unsigned ez=0;ez<base*base;++ez) {
            unsigned e=ez/base,z=ez%base;
            if (e==z) continue;
            for (unsigned m=0;m<base;++m) {
                if (m==z || m==e) continue;
                for (unsigned h=0;h<base;++h) {
                    if (h==m || h==z || h==e) continue;
                    for (unsigned a=0;a<base;++a) {
                        if (a==h || a==m || a==z || a==e) continue;
                        Shared v{h,a,m,e,z};
                        output[number(base,v)]=integrate(v,weights);
                    }
                }
            }
        }
        return output;
    }
};
}
