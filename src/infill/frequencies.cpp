#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

int main() {
    constexpr std::size_t rows = 1 + 26 + 676 + 17576 + 456976;
    std::vector<std::array<uint32_t,26>> counts(rows);
    uint64_t total = 0;
    std::string line;
    while (std::getline(std::cin,line)) {
        total += line.size();
        if (total > std::numeric_limits<uint32_t>::max()) return 2;
        std::array<std::size_t,5> context{};
        for (std::size_t i = 0; i < line.size(); ++i) {
            if (line[i] < 'A' || line[i] > 'Z') return 3;
            unsigned letter = line[i]-'A';
            for (int j = 4; j >= 0; --j) {
                if (i >= static_cast<std::size_t>(j)) ++counts[context[j]][letter];
                if (j < 4) context[j+1] = 26 * context[j] + letter + 1;
            }
        }
    }
    if (!std::cin.eof() || !total) return 4;
    std::cout.write(reinterpret_cast<char const*>(counts.data()), sizeof(counts.front()) * counts.size());
    return std::cout ? 0 : 5;
}
