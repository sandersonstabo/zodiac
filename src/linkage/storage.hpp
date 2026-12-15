#pragma once

#include <array>
#include <cstddef>
#include <memory>

namespace linkage {

struct Bins {
    std::array<std::unique_ptr<double[]>, 14> buffers;
    static constexpr size_t slots = 14;

    static std::pair<size_t,size_t> range(size_t count) {
        switch (count) {
            case 456976: return {0,8};
            case 11881376: return {8,12};
            case 308915776: return {12,slots};
            default: return {0,0};
        }
    }

    double* take(size_t count) {
        auto [begin,end] = range(count);
        for (size_t i = begin; i < end; ++i)
            if (buffers[i]) return buffers[i].release();
        return new double[count];
    }

    void give(double* data, size_t count) noexcept {
        auto [begin,end] = range(count);
        for (size_t i = begin; i < end; ++i)
            if (!buffers[i]) {
                buffers[i].reset(data);
                return;
            }
        delete[] data;
    }
};

inline Bins& buffers() {
    thread_local Bins memory;
    return memory;
}

struct Return {
    size_t count;
    void operator()(double* p) const noexcept {
        buffers().give(p,count);
    }
};

using Storage = std::unique_ptr<double[],Return>;

inline Storage allocate(size_t count) {
    return Storage(buffers().take(count),Return{count});
}

}
