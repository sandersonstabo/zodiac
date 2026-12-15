#pragma once

#include "reading.hpp"

#include <map>
#include <numeric>

namespace routes {
using Order = std::vector<size_t>;

inline Order stride(int size, int step, int start = 0) {
    if (size <= 0 || std::gcd(step, size) != 1) throw std::invalid_argument("Incomplete stride");
    Order route;
    for (int i = 0; i < size; ++i) route.push_back(((start + i * step) % size + size) % size);
    return route;
}

inline Order inverse(Order const& order) {
    Order result(order.size(), order.size());
    for (size_t i = 0; i < order.size(); ++i) {
        auto& slot = result.at(order[i]);
        if (slot != order.size()) throw std::invalid_argument("Duplicate position");
        slot = i;
    }
    return result;
}

inline Order diagonal(int rows, int columns, int last, int indent, int step = 2) {
    if (last < 1 || last > columns || indent < 0 || indent + last > columns || rows < 1
        || std::gcd(rows, columns) != 1 || std::gcd(step, columns) != 1)
        throw std::invalid_argument("Unsupported grid");
    Order output;
    for (int i = 0; i < rows * columns; ++i) {
        int row = i % rows, col = (i * step % columns + columns) % columns;
        if (row == rows - 1) {
            col -= indent;
            if (col < 0 || col >= last) continue;
        }
        output.push_back(row * columns + col);
    }
    return output;
}

struct Reading {
    std::string name;
    Order short_side;
    Order long_side;
};

inline std::vector<Reading> family() {
    auto x = stride(13, 1), y = stride(32, 1);
    auto a = diagonal(1, 13, 13, 0);
    std::vector<Reading> methods{
        {"direct", x, y},
        {"reverse", stride(13, -1, 12), stride(32, -1, 31)},
        {"reverse_x", stride(13, -1, 12), y},
        {"reverse_y", x, stride(32, -1, 31)},
        {"period19", stride(13, 19), stride(32, 19)},
        {"period19_inverse", inverse(stride(13, 19)), inverse(stride(32, 19))},
        {"diagonal_x", a, y},
        {"diagonal_x_inverse", inverse(a), y}
    };
    for (int indent = 0; indent < 3; ++indent) {
        auto b = diagonal(2, 17, 15, indent);
        auto suffix = std::to_string(indent);
        methods.push_back({"diagonal_" + suffix, a, b});
        methods.push_back({"diagonal_inverse_" + suffix, inverse(a), inverse(b)});
        methods.push_back({"diagonal_y_" + suffix, x, b});
        methods.push_back({"diagonal_y_inverse_" + suffix, x, inverse(b)});
    }
    return methods;
}
}
