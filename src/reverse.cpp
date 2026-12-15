#include "reverse.hpp"
#include <iostream>
#include <unordered_map>

struct Sample {
    uint64_t total = 0, rotations = 0, extendible = 0, completions = 0;

    void add(Assessment const& result) {
        ++total;
        if (auto rejection = std::get_if<Rejection>(&result)) {
            rotations += *rejection == Rejection::Shared;
            return;
        }
        ++rotations;
        auto count = std::get<Options>(result).count();
        extendible += count > 0;
        completions += count;
    }

    void print(std::string_view label) const {
        std::cout << label << '\t' << total << '\t' << rotations << '\t' << extendible << '\t' << completions << '\n';
    }
};

int scan_windows(Pattern const& x, Pattern const& y) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::unordered_map<std::string, bool> windows;
    std::string id, text;
    size_t offset;
    bool edges;
    while (std::cin >> id >> offset >> edges >> text) {
        if (text.size() == x.symbols.size()) continue;
        if (!y.matches(text) || !std::ranges::all_of(text, [](char c) { return c >= 'A' && c <= 'Z'; }))
            throw std::invalid_argument("Invalid Z32 window");
        windows[text] |= edges;
    }
    if (!std::cin.eof() || windows.empty()) return 2;
    Sample all, whole;
    for (auto const& [reading, word] : windows) {
        auto result = assess(x, y, reading);
        all.add(result);
        if (word) whole.add(result);
    }
    std::cout << "sample\tstrings\trotations\textendible\tcompletions\n";
    all.print("all");
    whole.print("whole");
    return 0;
}

int main(int argc, char** argv) {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    if (argc == 2 && std::string_view(argv[1]) == "--windows") return scan_windows(x, y);
    if (argc > 1) {
        std::string reading;
        for (int i = 1; i < argc; ++i)
            for (unsigned char c : std::string_view(argv[i])) {
                if (c >= 'a' && c <= 'z') c -= 32;
                if (c == ' ' || c == '\t' || c == '\n' || c == '\r') continue;
                if (c < 'A' || c > 'Z') {
                    std::cerr << "Expected ASCII letters or spaces\n";
                    return 2;
                }
                reading += c;
            }
        if (reading.size() != y.symbols.size()) {
            std::cerr << "Expected 32 letters\n";
            return 2;
        }
        auto result = assess(x, y, reading);
        if (auto rejected = std::get_if<Rejection>(&result)) {
            switch (*rejected) {
                case Rejection::Substitution: std::cout << "Repeated Z32 signs disagree\n"; break;
                case Rejection::Rotation: std::cout << "Fails rotation within Z32\n"; break;
                case Rejection::Shared: std::cout << "Fails shared rotation with Z13\n"; break;
            }
        } else {
            auto [r, n, k] = std::get<Options>(result);
            std::cout << "Unused letters " << r << "\nExisting choices for N " << n;
            if (r) std::cout << "\nChoices for K after the circle " << k;
            std::cout << "\nZ13 completions " << std::get<Options>(result).count() << '\n';
        }
        return 0;
    }
    auto all = count_keys("", y.symbols, 26).keys;
    mpz_class projected = 0, extendible = 0, joint = 0;
    std::cout << "unused\texisting_n\tavailable_k\tcompletions\tlong_strings\n";
    for (auto const& [options, count] : completions(x, y)) {
        projected += count;
        if (options.count()) extendible += count;
        joint += count * options.count();
        auto [r, n, k] = options;
        std::cout << r << '\t' << n << '\t' << k << '\t' << options.count() << '\t' << count << '\n';
    }
    if (joint != count_keys(x.symbols, y.symbols, 26).keys) throw std::logic_error("Joint count disagrees");
    std::cerr << "Long strings " << all << "\nProjection " << projected << "\nExtendible " << extendible
              << "\nJoint " << joint << '\n';
}
