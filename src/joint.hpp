#pragma once

#include "pattern.hpp"
#include <array>
#include <bit>
#include <cstdint>

struct Frequency {
    uint64_t total = 0;
    bool whole = false;
    bool first = false;
    bool second = false;
    bool diverse = false;

    void add(std::string_view text, bool word_edges, int shard) {
        if (!total) {
            uint32_t mask = 0;
            for (char letter : text) mask |= 1u << (letter - 'A');
            diverse = std::popcount(mask) >= (text.size() == 13 ? 5 : 8);
        }
        ++total;
        whole |= word_edges;
        first |= shard <= 10;
        second |= shard >= 11;
    }
};

struct Counts {
    uint64_t distinct = 0;
    uint64_t occurrences = 0;
    uint64_t whole = 0;
    uint64_t first = 0;
    uint64_t second = 0;
    uint64_t diverse = 0;

    void add(Frequency const& a, Frequency const& b) {
        ++distinct;
        occurrences += a.total * b.total;
        whole += a.whole && b.whole;
        first += a.first && b.first;
        second += a.second && b.second;
        diverse += a.diverse && b.diverse;
    }
};

inline std::string project(Pattern const& pattern, std::string_view text, std::string_view signs) {
    std::string out;
    for (auto sign : signs) out += text.at(pattern.symbols.find(sign));
    return out;
}

struct Assignment {
    std::string signs;
    Counts counts;
};

class Assignments {
    std::string options;
    size_t width;
    std::vector<size_t> positions;

    template<class Emit>
    void visit(std::string_view target, std::array<uint32_t, 26> const& masks, uint32_t used, size_t index, Emit& emit) const {
        if (target.empty()) {
            emit(index);
            return;
        }
        auto available = masks[target.front() - 'A'] & ~used;
        while (available) {
            auto bit = available & (0u - available);
            visit(target.substr(1), masks, used | bit, index * options.size() + std::countr_zero(bit), emit);
            available ^= bit;
        }
    }

public:
    std::vector<Assignment> values;

    Assignments(Pattern const& pattern, std::string pool, size_t slots) : options(std::move(pool)), width(slots) {
        if (options.size() > 26 || width > options.size() || width == 0) throw std::invalid_argument("Invalid assignment pool");
        size_t count = 1;
        for (size_t i = 0; i < width; ++i) count *= options.size();
        values.resize(count);
        for (char sign : options) positions.push_back(pattern.symbols.find(sign));
        for (size_t i = 0; i < count; ++i) {
            auto code = i;
            std::string signs;
            for (size_t j = 0; j < width; ++j) {
                char sign = options[code % options.size()];
                if (signs.find(sign) != std::string::npos) break;
                signs.insert(signs.begin(), sign);
                code /= options.size();
            }
            if (signs.size() == width) values[i].signs = signs;
        }
    }

    std::array<uint32_t, 26> masks(std::string_view text) const {
        std::array<uint32_t, 26> result{};
        for (size_t i = 0; i < positions.size(); ++i) result[text.at(positions[i]) - 'A'] |= 1u << i;
        return result;
    }

    template<class Emit>
    void each(std::string_view target, std::array<uint32_t, 26> const& available, Emit emit) const {
        if (target.size() != width) throw std::invalid_argument("Incorrect number of slots");
        visit(target, available, 0, 0, emit);
    }
};

using Letters = std::array<int, 26>;

inline Letters load_capacity(std::string const& name) {
    std::ifstream input("data/solutions/" + name + "-key.tsv");
    Letters capacity{};
    char sign, letter;
    while (input >> sign >> letter) ++capacity[letter - 'A'];
    if (!input.eof()) throw std::runtime_error("Invalid capacity table");
    return capacity;
}

inline Letters usage(Pattern const& pattern, std::string_view text, std::string_view skip = {}) {
    Letters result{};
    for (char sign : pattern.distinct)
        if (skip.find(sign) == std::string_view::npos) ++result[text.at(pattern.symbols.find(sign)) - 'A'];
    return result;
}

inline int deficit(Letters const& left, Letters const& right, Letters const& capacity) {
    int missing = 0;
    for (size_t i = 0; i < capacity.size(); ++i) missing += std::max(0, left[i] + right[i] - capacity[i]);
    return missing;
}
