#include "deviations.hpp"
#include <iostream>

void show(std::string const& code, size_t n) {
    auto route = reading_order(code);
    auto symbols = in_order(read_pattern(code).symbols.substr(0,route.size()),route).substr(0,n);
    auto text = Solution(code).decode(symbols);
    auto costs = spacing::evaluate(symbols,text,lapses::groups(code));
    for (size_t i = 0; i < n; ++i) {
        std::cout << code << '\t' << n << '\t' << i+1 << '\t' << text[i] << '\t' << costs[i].literal;
        for (auto v : costs[i].hidden) std::cout << '\t' << (v ? std::to_string(*v) : "-");
        std::cout << '\n';
    }
}

int main() {
    std::cout << "source\tlength\tsite\tliteral\tbaseline";
    for (char c = 'A'; c <= 'Z'; ++c) std::cout << '\t' << c;
    std::cout << '\n';
    show("z408",272);
    show("z408",390);
    show("z340",340);
    return std::cout ? 0 : 1;
}
