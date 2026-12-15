#include "evidence.hpp"
#include "joint.hpp"
#include <iostream>
#include <unordered_set>

struct ShortCounts {
    uint64_t total = 0, rotation = 0, projected = 0;
    std::array<uint64_t, 4> cost{};

    void add(std::string_view cipher, std::string_view plain, std::string_view other, Letters const& capacity) {
        Observation observed;
        observed.read(cipher, plain);
        ++total;
        rotation += observed.exceptions() == 0;
        projected += std::ranges::all_of(observed.cycles, [&](auto const& cycle) {
            return rotations_fit(cycle.signs, cipher, other);
        });
        if (auto exceptions = observed.constrained(capacity)) ++cost.at(*exceptions);
    }

    void print(std::string_view source, std::string_view profile) const {
        std::cout << source << '\t' << profile << '\t' << total << '\t' << rotation << '\t' << projected;
        for (auto n : cost) std::cout << '\t' << n;
        std::cout << '\n';
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    std::unordered_set<std::string> strings;
    std::string id, text;
    size_t offset;
    bool whole;
    while (std::cin >> id >> offset >> whole >> text) {
        if (text.size() == y.symbols.size()) continue;
        if (!x.matches(text) || !std::ranges::all_of(text, [](char c) { return c >= 'A' && c <= 'Z'; }))
            throw std::invalid_argument("Invalid Z13 window");
        strings.insert(text);
    }
    if (!std::cin.eof() || strings.empty()) return 2;
    std::cout << "sample\tprofile\tstrings\trotation\tprojected\tperfect\tone\ttwo\tmore\n";
    for (std::string name : {"z408", "z340"}) {
        auto capacity = load_capacity(name);
        ShortCounts sample;
        for (auto const& a : strings) sample.add(x.symbols, a, y.symbols, capacity);
        sample.print("input", name);
        auto source = read_pattern(name).symbols.substr(0, name == "z408" ? 390 : 340);
        std::ifstream in("data/solutions/" + name + "-key.tsv");
        std::array<char, 128> key{};
        char sign, letter;
        while (in >> sign >> letter) key.at(static_cast<unsigned char>(sign)) = letter;
        std::string reading;
        for (unsigned char c : source) reading += key.at(c);
        ShortCounts control;
        for (size_t i = 0; i + 13 <= source.size(); ++i)
            control.add(std::string_view(source).substr(i, 13), std::string_view(reading).substr(i, 13), "", capacity);
        control.print("solved", name);
    }
}
