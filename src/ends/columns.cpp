#include "placement.hpp"

#include <iostream>

namespace ends {

constexpr auto all_groups = std::array{"free", "fixed", "hook", "marks", "light", "single", "shape"};
constexpr unsigned x_capitals = 1u << 0 | 1u << 2 | 1u << 3;
constexpr unsigned intersection = x_capitals | 1u << hook | 1u << cross;

struct OrderTests {
    bool full;
    bool reduced;
    int prior;
};

struct FixedSigns {
    Shared aim{};
    Order priority{};
    std::array<std::array<unsigned,13>,8> shifts{};

    FixedSigns(const std::string& x, const std::string& y, std::string_view before) {
        auto board = Board(y);
        std::size_t n = 0;
        for (std::size_t i = 0; i < y.size(); ++i) if (x.find(y[i]) != x.npos) {
            if (board.index[i]<0) throw std::logic_error("Shared sign is repeated");
            auto s = names.find(y[i]);
            aim.at(n++) = s;
            for (int j = 0; j < 13; ++j) shifts[s][j] = 1u << ((26+j-board.index[i])%13);
        }
        if (n != 5) throw std::logic_error("Unexpected shared sign count");
        n = 0;
        priority.fill(255);
        for (std::size_t i = 0; i < before.size(); ++i) {
            char c = before[i%2 ? i/2 : before.size()-1-i/2];
            if (x.find(c) != x.npos) priority[names.find(c)] = n++;
        }
        if (n != 6) throw std::logic_error("Unexpected earlier overlap");
    }

    OrderTests assess(const Order& order) const {
        int d = 0;
        for (std::size_t i = 0; i < order.size(); ++i) {
            auto u = priority[order[i]];
            if (u == 255) continue;
            for (std::size_t j = 0; j < i; ++j) {
                auto v = priority[order[j]];
                d += v != 255 && v > u;
            }
        }
        return {restrict_to(alternate(order),intersection) == aim,
            alternate(restrict_to(order,intersection)) == aim,d};
    }

    int matches(const Input& x) const {
        unsigned a = 0, b = 0, c = 0, d = 0, e = 0;
        for (std::size_t i = 0; i < x.size(); ++i) {
            auto r = shifts[x[i]][i];
            e |= d & r;
            d |= c & r;
            c |= b & r;
            b |= a & r;
            a |= r;
        }
        return e ? 5 : d ? 4 : c ? 3 : b ? 2 : a ? 1 : 0;
    }
};

constexpr int extent = 6*16*2*2*7;
using Totals = std::array<std::uint64_t,extent>;

constexpr int address(bool full, bool reduced, int prior, int group, int matches) {
    return ((((full*2 + reduced)*16 + prior)*7 + group)*6 + matches);
}

int category(const Input& x, const Input& target) {
    if (x[4] != 7 || x[6] != 7 || x[8] != 7) return 0;
    unsigned odd = 0;
    for (int i = 0; i < 13; i+=2) odd |= 1u << x[i];
    if (odd & (1u << hook)) return 1;
    if (odd & (1u << cross)) return 2;
    if (odd & (1u << 4)) return 3;
    if (odd & (1u << 3)) return 4;
    for (int i = 0; i < 13; ++i) if (counts[x[i]] != counts[target[i]]) return 5;
    return 6;
}

struct Run {
    const Input& ref;
    const FixedSigns& fixed;
    const Order& order;
    const OrderTests tests;
    Totals& histogram;
    Order left = counts;
    Input x{};

    void fill(int i, int used) {
        if (i == 13) {
            auto maximum = fixed.matches(x);
            auto group = category(x,ref);
            ++histogram[address(tests.full,tests.reduced,tests.prior,group,maximum)];
            return;
        }
        for (int j = 0; j < std::min(used+1,8); ++j) {
            auto s = order[j];
            if (!left[s]) continue;
            x[i] = s;
            --left[s];
            fill(i+1,used+(j==used));
            ++left[s];
        }
    }
};

Totals collect(const Input& ref, const FixedSigns& fixed) {
    std::vector<Order> orders;
    std::array<int,8> sequence{0,1,2,3,4,5,6,7};
    do {
        Order order{};
        std::ranges::copy(sequence,order.begin());
        orders.push_back(order);
    } while (std::ranges::next_permutation(sequence).found);
    Totals combined{};
    #pragma omp parallel
    {
        Totals local{};
        #pragma omp for schedule(dynamic,24)
        for (std::size_t i = 0; i < orders.size(); ++i) {
            Run{ref,fixed,orders[i],fixed.assess(orders[i]),local}.fill(0,0);
        }
        #pragma omp critical
        for (int i = 0; i < extent; ++i) combined[i] += local[i];
    }
    if (std::accumulate(combined.begin(),combined.end(),std::uint64_t{0}) != 129729600)
        throw std::logic_error("Incomplete census");
    return combined;
}

void print_breakdown(const Totals& histogram) {
    std::cout << "group\tfull\treduced\tdistance\tmaximum\tcount\n";
    for (int g = 0; g < 7; ++g)
        for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b)
            for (int d = 0; d < 16; ++d) for (int m = 0; m <= 5; ++m) {
                auto n = histogram[address(a,b,d,g,m)];
                if (n) std::cout << all_groups[g] << '\t' << a << '\t' << b << '\t'
                    << d << '\t' << m << '\t' << n << '\n';
            }
}

}

int main() {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    auto prev = read_pattern("z340");
    auto ref = ends::encode(x.symbols);
    ends::FixedSigns fixed(x.symbols,y.symbols,prev.distinct);
    ends::print_breakdown(ends::collect(ref,fixed));
}
