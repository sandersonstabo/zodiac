#pragma once
#include <array>
#include <bit>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <limits>
#include <stdexcept>
#include <ranges>
#include <string>
#include <vector>

namespace infill {
using Cost = std::uint64_t;
using Mask = std::uint32_t;
using Range = std::vector<Mask>;
using Weights = std::vector<std::array<float,26>>;
constexpr unsigned contexts = 475255;
constexpr Mask all = (1u << 26) - 1;
constexpr Mask needed = (1u << 5) | (1u << 12);
constexpr Cost infinity = std::numeric_limits<Cost>::max() / 2;
constexpr double scale = 4294967296.0;

inline Weights load(std::string const& path) {
    static_assert(std::endian::native == std::endian::little && sizeof(float) == 4);
    Weights values(contexts);
    std::ifstream stream(path, std::ios::binary);
    stream.read(reinterpret_cast<char*>(values.data()),sizeof(values.front())*values.size());
    if (!stream || stream.peek() != EOF) throw std::invalid_argument("Incorrect weight file size");
    for (auto const& row : values) {
        for (float v : row)
            if (!(v > 0 && v <= 1)) throw std::invalid_argument("Invalid weight");
    }
    return values;
}

struct Task {
    std::string id, visible, truth;
    bool require;
    std::vector<int> order;
    std::vector<Range> rows;
};

inline Task read(std::istream& input, std::string const& name) {
    Task task{};
    task.id = name;
    int count = 0;
    input >> task.visible >> task.truth >> task.require >> count;
    auto size = task.visible.size();
    auto holes = std::ranges::count(task.visible,'.');
    if (size > 32 || !holes || task.visible.find_first_not_of(".ABCDEFGHIJKLMNOPQRSTUVWXYZ") != std::string::npos
        || count <= 0 || count > 10000) throw std::invalid_argument("Invalid query header");
    if (task.truth != "-") {
        if (task.truth.size() != size || task.truth.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZ") != std::string::npos
            || count != 1 || task.require) throw std::invalid_argument("Invalid control");
        for (unsigned p = 0; p < size; ++p)
            if (task.visible[p] != '.' && task.truth[p] != task.visible[p])
                throw std::invalid_argument("Contradictory control letters");
    }
    auto seen = task.visible;
    task.order.resize(holes);
    for (int& pos : task.order) {
        if (!(input >> pos) || pos < 0 || pos >= static_cast<int>(size) || seen[pos] != '.')
            throw std::invalid_argument("Invalid gap order");
        seen[pos] = 'X';
    }
    task.rows.resize(count,Range(size));
    for (auto& row : task.rows)
        for (int pos : task.order)
            if (!(input >> row[pos]) || !row[pos] || row[pos] > all || (task.truth != "-" && row[pos] != all))
                throw std::invalid_argument("Invalid letter choices");
    return task;
}

struct Factor {
    int center, from, to;
    auto operator<=>(Factor const&) const = default;
};
using Group = std::vector<Factor>;

inline std::vector<Group> split(Task const& task) {
    Group parts;
    std::string state = task.visible;
    std::array<int,32> group{};
    for (int p : task.order) {
        int root = p;
        auto include = [&](int q) {
            if (state[q] != '*') return;
            int old = group[q];
            for (int& j : group) if (j == old) j = root;
        };
        int a = p, b = p;
        while (a > 0 && a > p-4 && state[a-1] != '.') include(--a);
        while (b+1 < static_cast<int>(state.size()) && b < p+4 && state[b+1] != '.') include(++b);
        group[p] = root;
        state[p] = '*';
        parts.push_back({p,a,b});
    }
    std::vector<Group> out(state.size());
    for (auto f : parts) {
        out[group[f.center]].push_back(f);
    }
    std::erase_if(out, [](Group const& g) { return g.empty(); });
    return out;
}

constexpr unsigned shift(unsigned state, unsigned letter) {
    if (state >= 18279) state = (state - 18279) % 17576 + 703;
    return 26 * state + 1 + letter;
}

using Distribution = std::array<Cost,26>;

inline Distribution score(Weights const& model, unsigned left, std::string const& word, Factor f) {
    Distribution result;
    double values[26], sum = 0;
    for (unsigned c = 0; c != 26; ++c) {
        unsigned context = shift(left,c);
        double value = model[left][c];
        for (int i = f.center+1; i <= f.to; ++i) {
            unsigned actual = word[i]-'A';
            value *= model[context][actual];
            context = shift(context,actual);
        }
        sum += value;
        values[c] = value;
    }
    for (unsigned c = 0; c != 26; ++c)
        result[c] = (static_cast<Cost>(std::llround(-std::log(values[c]/sum)*scale)) << 5) | c;
    std::ranges::sort(result);
    return result;
}

class Forecast {
    struct Entry {
        Cost id = infinity;
        Distribution order{};
    };
    Weights const& model;
    std::vector<Entry> cache;
public:
    explicit Forecast(Weights const& source, unsigned bits = 16)
        : model(source), cache(1u << bits) {}
    Distribution const& predict(std::string const& word, Factor f) {
        unsigned left = 0, right = 0;
        for (int i = f.from; i < f.center; ++i) left = shift(left,word[i]-'A');
        for (int i = f.center+1; i <= f.to; ++i) right = shift(right,word[i]-'A');
        Cost key = static_cast<Cost>(left) * contexts + right;
        auto& row = cache[(key ^ (key >> 16) ^ (key >> 32)) & (cache.size()-1)];
        if (row.id != key) {
            row.id = key;
            row.order = score(model,left,word,f);
        }
        return row.order;
    }

    Cost cost(std::string const& word, Group const& group) {
        Cost total = 0;
        for (auto f : group) {
            auto const& dist = predict(word,f);
            for (auto step : dist) if ((step & 31) == unsigned(word[f.center]-'A')) total += step >> 5;
        }
        return total;
    }
};
}
