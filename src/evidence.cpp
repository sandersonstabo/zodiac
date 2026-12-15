#include "evidence.hpp"
#include <iostream>

struct Summary {
    size_t total = 0, balanced = 0, independent = 0, separate_orders = 0;
    std::array<size_t, 4> costs{};

    void add(std::string_view x, std::string_view y, std::string_view a, std::string_view b) {
        Observation observed;
        observed.read(x, a);
        observed.read(y, b);
        ++total;
        auto fits = [&](Rule rule) {
            return std::ranges::all_of(observed.cycles, [&](auto const& cycle) {
                return cycle.signs.size() <= 1 || compatible(cycle.signs, x, y, rule);
            });
        };
        balanced += observed.balanced(x) && observed.balanced(y);
        independent += fits(Rule::SeparatePools);
        separate_orders += fits(Rule::SeparateOrders);
        auto exceptions = observed.exceptions();
        if ((exceptions == 0) != fits(Rule::SameOrder)) throw std::logic_error("Rotation checks disagree");
        ++costs[exceptions];
    }

    void report(std::string_view name) const {
        std::cout << name << '\t' << total << '\t' << balanced << '\t' << independent << '\t' << separate_orders;
        for (auto count : costs) std::cout << '\t' << count;
        std::cout << '\n';
    }
};

void control(std::string const& code, size_t length) {
    auto text = read_pattern(code).symbols.substr(0, length);
    std::ifstream input("data/solutions/" + code + "-key.tsv");
    std::array<char, 128> key{};
    char sign, letter;
    while (input >> sign >> letter) key.at(static_cast<unsigned char>(sign)) = letter;
    std::string plain;
    for (unsigned char c : text) plain += key[c];
    Summary all, five;
    for (size_t i = 0; i + 13 <= text.size(); ++i) {
        auto short_code = std::string_view(text).substr(i, 13);
        auto a = std::string_view(plain).substr(i, 13);
        auto distinct = Pattern(short_code).distinct;
        for (size_t j = 0; j + 32 <= text.size(); ++j) {
            if (i < j + 32 && j < i + 13) continue;
            auto long_code = std::string_view(text).substr(j, 32);
            auto b = std::string_view(plain).substr(j, 32);
            all.add(short_code, long_code, a, b);
            if (std::ranges::count_if(distinct, [&](char s) { return long_code.find(s) != std::string_view::npos; }) == 5)
                five.add(short_code, long_code, a, b);
        }
    }
    all.report(code);
    five.report(code + "-five");
}

int main() {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    std::cout << "sample\tpairs\tbalanced\tseparate_pools\tseparate_orders\tperfect\tone\ttwo\tmore\n";
    Summary pairs, diverse, whole, capacity;
    std::string line;
    std::getline(std::cin, line);
    std::string a, b;
    bool edges, varied;
    int missing408, missing340;
    while (std::cin >> a >> b >> edges >> varied >> missing408 >> missing340) {
        pairs.add(x, y, a, b);
        if (varied) diverse.add(x, y, a, b);
        if (varied && edges) whole.add(x, y, a, b);
        if (!missing408 || !missing340) capacity.add(x, y, a, b);
    }
    if (!std::cin.eof()) throw std::invalid_argument("Invalid pairs table");
    pairs.report("all");
    diverse.report("diverse");
    whole.report("diverse-word");
    capacity.report("either-capacity");
    control("z408", 390);
    control("z340", 340);
}
