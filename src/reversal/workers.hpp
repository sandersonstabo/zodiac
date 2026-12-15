#pragma once
#if defined(_OPENMP)
#include <omp.h>
#endif

namespace reversal {
inline unsigned workers() {
#if defined(_OPENMP)
    return omp_get_max_threads();
#else
    return 1;
#endif
}

inline unsigned current() {
#if defined(_OPENMP)
    return omp_get_thread_num();
#else
    return 0;
#endif
}
}
