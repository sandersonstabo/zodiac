#pragma once

#include "../pattern.hpp"

#include <array>
#include <cstdint>
#include <numeric>
#include <ranges>

namespace ends {

using Sign = std::uint8_t;
using Input = std::array<Sign,13>;
using Order = std::array<Sign,8>;
using Shared = std::array<Sign,5>;
using Positions = std::array<int,3>;
using Mask = std::uint64_t;

constexpr std::string_view names = "ANMEK[z0";
constexpr Order counts = {2,2,2,1,1,1,1,3};
constexpr Sign hook = 5;
constexpr Sign cross = 6;

inline Input encode(std::string_view raw) {
    if (raw.size() != 13) throw std::invalid_argument("Expected 13 positions");
    Input x{};
    Order got{};
    for (int i = 0; i < 13; ++i) {
        auto j = names.find(raw[i]);
        if (j == names.npos) throw std::invalid_argument("Unknown Z13 sign");
        x[i] = j;
        ++got[j];
    }
    if (got != counts) throw std::invalid_argument("Unexpected multiplicities");
    return x;
}

inline Order appearance(const Input& x) {
    Order v{};
    unsigned seen = 0;
    int n = 0;
    for (Sign s : x) {
        unsigned bit = 1u << s;
        if (seen & bit) continue;
        v[n++] = s;
        seen |= bit;
    }
    return v;
}

template<std::size_t N>
inline std::array<Sign,N> alternate(const std::array<Sign,N>& order) {
    std::array<Sign,N> out{};
    for (std::size_t i = 0; i < N; ++i)
        out[i] = order[i % 2 ? i/2 : N-1-i/2];
    return out;
}

inline Shared restrict_to(const Order& order, unsigned subset) {
    Shared out{};
    int i = 0;
    for (auto c : order) if ((subset >> c) & 1) out[i++] = c;
    return out;
}

inline unsigned code(const Shared& s) {
    unsigned id = 0;
    for (auto c : s) id = (id << 3) | c;
    return id;
}

inline Mask edge(Sign a, Sign b) {
    return Mask{1} << (8*a + b);
}

struct Board {
    std::array<int,32> index{};
    std::array<int,15> capitals{};
    std::array<int,11> others{};
    Positions target{};
    int left = -1;
    int right = -1;

    explicit Board(std::string_view y) {
        if (y.size() != 32) throw std::invalid_argument("Expected 32 positions");
        index.fill(-1);
        int n = 0, a = 0, b = 0;
        for (int j = 0; j < 32; ++j) {
            if (std::ranges::count(y,y[j]) != 1) continue;
            index[j] = n++;
            if (uppercase(y[j])) capitals.at(a++) = j;
            else others.at(b++) = j;
            if (y[j] == '[') left = j;
            if (y[j] == 'z') right = j;
        }
        if (a != 15 || b != 11 || left < 0 || right < 0) throw std::invalid_argument("Unexpected mask");
        for (int i = 0; i < 3; ++i) {
            auto cell = y.find("AME"[i]);
            if (cell == y.npos || index[cell] < 0) throw std::invalid_argument("Missing target");
            target[i] = cell;
        }
        if (!std::ranges::is_sorted(target)) throw std::invalid_argument("Unexpected target order");
    }
};

struct Candidate {
    Mask adjacent{};
    Mask skip{};
    std::array<Sign,3> starts{};
    std::array<Sign,3> labels{};
    bool narrow{};
    bool possible{};
    bool actual{};
};

struct Result {
    int total{};
    int possible{};
    int actual{};
    bool operator==(const Result&) const = default;
};

struct Counts {
    Result unrestricted;
    Result narrow;
    bool operator==(const Counts&) const = default;
};

struct Lookup {
    std::vector<std::vector<Candidate>> groups;
    int hook_index;
    int cross_index;

    explicit Lookup(const Board& board, int left, int right) :
        groups(1 << 15), hook_index(board.index.at(left)), cross_index(board.index.at(right)) {
        if (left == right || std::ranges::find(board.others,left) == board.others.end() ||
                std::ranges::find(board.others,right) == board.others.end())
            throw std::invalid_argument("Special signs must use distinct noncapital slots");
        for (int i : board.capitals) for (int j : board.capitals) if (i < j)
            for (int k : board.capitals) if (j < k)
                add_panel(board, {i,j,k}, left, right);
    }

    void add_panel(const Board& board, Positions p, int left, int right) {
        std::array<int,5> positions{p[0],p[1],p[2],left,right};
        Shared rank{0,1,2,3,4};
        std::ranges::sort(rank,{},[&](auto i) { return positions[i]; });
        auto [lo,hi] = std::ranges::minmax(positions | std::views::transform([](int i) {return i % 17;}));
        Candidate base{};
        base.narrow = hi-lo < 5;
        for (int i = 0; i < 3; ++i) base.starts[i] = board.index[p[i]]%13;
        for (Sign a = 0; a < 5; ++a) for (Sign b = 0; b < 5; ++b) if (a != b)
            for (Sign c = 0; c < 5; ++c) if (c != b && c != a) {
                Shared labels{a,b,c,hook,cross};
                Shared order{};
                auto candidate = base;
                candidate.labels = {a,b,c};
                candidate.possible = p == board.target && a < 3 && b < 3 && c >= 3;
                candidate.actual = p == board.target && a == 0 && b == 2 && c == 3;
                for (int u = 0; u < 5; ++u) {
                    order[u] = labels[rank[u]];
                    for (int v = 0; v < 5; ++v) {
                        int d = positions[v] - positions[u];
                        if (d == 1) candidate.adjacent |= edge(labels[u],labels[v]);
                        if (d == 2) candidate.skip |= edge(labels[u],labels[v]);
                    }
                }
                if (candidate.adjacent && candidate.skip) groups[code(order)].push_back(candidate);
            }
    }

    std::vector<Candidate> select(const Order& order) const {
        std::vector<Candidate> out;
        auto outer = alternate(order);
        for (Sign a = 0; a < 5; ++a) for (Sign b = a+1; b < 5; ++b)
            for (Sign c = b+1; c < 5; ++c) {
                unsigned subset = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<hook)|(1u<<cross);
                auto predicted = restrict_to(outer, subset);
                if (predicted != alternate(restrict_to(order,subset))) continue;
                auto const& group = groups[code(predicted)];
                out.insert(out.end(),group.begin(),group.end());
            }
        return out;
    }

    Counts evaluate(const Input& x, const std::vector<Candidate>& group) const {
        Counts totals{};
        if (group.empty()) return totals;
        Mask one = 0, two = 0;
        int r1 = 0, r2 = 0;
        for (int i = 0; i < 13; ++i) {
            if (i > 0) one |= edge(x[i-1],x[i]);
            if (i > 1) two |= edge(x[i-2],x[i]);
            if (x[i] == hook) r1 = (i+26-hook_index)%13;
            if (x[i] == cross) r2 = (i+26-cross_index)%13;
        }
        std::array<Sign,26> repeated{};
        std::copy(x.begin(),x.end(),repeated.begin());
        std::copy(x.begin(),x.end(),repeated.begin()+13);
        for (auto const& p : group) {
            if (!(p.adjacent & one) || !(p.skip & two)) continue;
            auto score = [&](int r) {
                return (repeated[p.starts[0]+r] == p.labels[0]) +
                       (repeated[p.starts[1]+r] == p.labels[1]) +
                       (repeated[p.starts[2]+r] == p.labels[2]);
            };
            if (r1 == r2 ? score(r1) < 2 : score(r1) < 3 && score(r2) < 3) continue;
            auto record = [&](Result& r) {
                ++r.total;
                r.possible += p.possible;
                r.actual += p.actual;
            };
            record(totals.unrestricted);
            if (p.narrow) record(totals.narrow);
        }
        return totals;
    }

    Counts score(const Input& x) const { return evaluate(x,select(appearance(x))); }
};

}
