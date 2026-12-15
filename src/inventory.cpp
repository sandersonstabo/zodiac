#include "inventory.hpp"
#include "joint.hpp"
#include "rotation.hpp"
#include <iostream>

int main() {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    std::cout << "inventory\tletters\tshort_partitions\tjoint_partitions\tshort_strings\tjoint_strings\n";
    for (std::string name : {"free", "z408", "z340"}) {
        Sizes sizes{};
        if (name != "free")
            for (auto n : Solution(name).capacity) ++sizes.at(n);
        std::array<uint64_t, 9> short_count{}, joint_count{}, short_partitions{}, joint_partitions{};
        Partitions(x.distinct, x.symbols, "").each([&](auto const& blocks) {
            std::vector<Demand> demands;
            bool extends = true;
            for (auto mask : blocks) {
                auto group = subset(x.distinct, mask);
                bool closed = std::ranges::any_of(group, [&](char c) { return std::ranges::count(x.symbols, c) > 1; });
                demands.push_back({group.size(), closed});
                extends &= rotations_fit(group, x.symbols, y.symbols);
            }
            uint64_t count = 1;
            if (name == "free") {
                for (size_t i = 0; i < blocks.size(); ++i) count *= 26 - i;
            } else count = assign(demands, 0, sizes);
            if (!count) return;
            auto n = blocks.size();
            short_count.at(n) += count;
            ++short_partitions.at(n);
            if (extends) {
                joint_count.at(n) += count;
                ++joint_partitions.at(n);
            }
        });
        for (size_t i = 1; i <= x.distinct.size(); ++i)
            if (short_count.at(i)) std::cout << name << '\t' << i << '\t' << short_partitions[i] << '\t'
                 << joint_partitions[i] << '\t' << short_count[i] << '\t' << joint_count[i] << '\n';
    }
}
