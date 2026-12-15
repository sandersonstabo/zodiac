#pragma once

#include <cstddef>
#if defined(__AVX512F__)
#include <immintrin.h>
#endif

namespace linkage {

struct Axis {
    double const* row;
    size_t increment;

    double const* at(size_t i) const {
        return row + i*increment;
    }
};

#if defined(__AVX512F__)

struct Wide {
    __m512d a,b,c,d;

    static Wide zero() {
        auto v = _mm512_setzero_pd();
        return {v,v,v,v};
    }

    static Wide load(double const* src) {
        return {_mm512_loadu_pd(src),_mm512_loadu_pd(src+8),
                _mm512_loadu_pd(src+16),_mm512_maskz_loadu_pd(3,src+24)};
    }

    void product(Wide other) {
        a = _mm512_mul_pd(a,other.a);
        b = _mm512_mul_pd(b,other.b);
        c = _mm512_mul_pd(c,other.c);
        d = _mm512_mul_pd(d,other.d);
    }

    void accumulate(Wide other, double v) {
        auto multiplier = _mm512_set1_pd(v);
        a = _mm512_fmadd_pd(other.a,multiplier,a);
        b = _mm512_fmadd_pd(other.b,multiplier,b);
        c = _mm512_fmadd_pd(other.c,multiplier,c);
        d = _mm512_fmadd_pd(other.d,multiplier,d);
    }

    void store(double* dest) const {
        _mm512_storeu_pd(dest,a);
        _mm512_storeu_pd(dest+8,b);
        _mm512_storeu_pd(dest+16,c);
        _mm512_mask_storeu_pd(dest+24,3,d);
    }
};

template<int vectors>
inline void packed_sum(double* out, Axis const* sv, int count, Axis const* vv) {
    auto result = Wide::zero();
    for (int j = 0; j < 26; ++j) {
        auto entry = Wide::load(vv[0].at(j));
        for (int k = 1; k < vectors; ++k) entry.product(Wide::load(vv[k].at(j)));
        double factor = 1.0;
        if (count) factor = *sv[0].at(j);
        if (count >= 2) factor *= *sv[1].at(j);
        for (int k = 2; k < count; ++k) factor *= *sv[k].at(j);
        result.accumulate(entry,factor);
    }
    result.store(out);
}

inline bool packed(double* out, Axis const* sv, int count, Axis const* vv, int vectors) {
    switch (vectors) {
        case 1: packed_sum<1>(out,sv,count,vv); return true;
        case 2: packed_sum<2>(out,sv,count,vv); return true;
        case 3: packed_sum<3>(out,sv,count,vv); return true;
        case 4: packed_sum<4>(out,sv,count,vv); return true;
        default: return false;
    }
}

#else

inline bool packed(double*, Axis const*, int, Axis const*, int) { return false; }

#endif

}
