#include "keys.hpp"
#include <iostream>

int main(int argc, char** argv) {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    if (argc != 1 && argc != 3) throw std::invalid_argument("Pass both ciphertexts or neither");
    if (argc == 3) {
        x = Pattern(argv[1]);
        y = Pattern(argv[2]);
    }
    Constraints test(x.symbols, y.symbols);
    for (auto const& edge : test.conflicts) std::cerr << edge << '\n';
    std::string order;
    for (char sign : y.symbols)
        if (x.distinct.find(sign) != std::string::npos) order += sign;
    if (order.empty() || order.size() > 5 || Pattern(order).distinct.size() != order.size())
        throw std::invalid_argument("Expected one to five shared signs, each occurring once in the second text");
    std::cout << "order\tshort\treset\tcontinuous\tcore_partitions\tkeys\tseparate_orders\tseparate_pools\n";
    auto base = Partitions(x.distinct, x.symbols, "").count();
    auto permutation = order;
    std::ranges::sort(permutation);
    do {
        auto variant = y.symbols;
        for (auto& sign : variant) {
            auto pos = order.find(sign);
            if (pos != std::string::npos) sign = permutation[pos];
        }
        auto reset = Partitions(x.distinct, x.symbols, permutation).count();
        auto continuous = Partitions(x.distinct, x.symbols + permutation, "").count();
        auto total = count_keys(x.symbols, variant, 26);
        std::cout << permutation << '\t' << base << '\t' << reset << '\t' << continuous
                  << '\t' << total.partitions << '\t' << total.keys
                  << '\t' << count_keys(x.symbols, variant, 26, Rule::SeparateOrders).keys
                  << '\t' << count_keys(x.symbols, variant, 26, Rule::SeparatePools).keys << '\n';
    } while (std::next_permutation(permutation.begin(), permutation.end()));
}
