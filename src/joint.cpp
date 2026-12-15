#include "joint.hpp"
#include <iostream>
#include <unordered_map>

using Corpus = std::unordered_map<std::string, Frequency>;

Letters load_capacity(std::string const& name) {
    std::ifstream input("data/solutions/" + name + "-key.tsv");
    Letters capacity{};
    char sign, letter;
    while (input >> sign >> letter) ++capacity[letter - 'A'];
    if (!input.eof()) throw std::runtime_error("Invalid capacity table");
    return capacity;
}

void write_table(Assignments const& table, std::string_view test, std::string_view fixed) {
    for (auto const& [signs, counts] : table.values) {
        if (signs.empty()) continue;
        std::cout << test << '\t' << signs << fixed << '\t' << counts.distinct << '\t' << counts.occurrences
                  << '\t' << counts.whole << '\t' << counts.first << '\t' << counts.second << '\t' << counts.diverse << '\n';
    }
}

struct Entry {
    std::string_view text;
    Frequency frequency;
    std::string shared;
};

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("Expected path for matching pairs");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    auto cap408 = load_capacity("z408");
    auto cap340 = load_capacity("z340");
    std::string shared = "AEM[z";
    std::string pool;
    for (char sign : y.distinct)
        if (sign >= 'A' && sign <= 'Z' && std::ranges::count(y.symbols, sign) == 1) pool += sign;
    Assignments placement(y, pool, 3), order(y, shared, 5);

    Corpus xs, ys;
    std::string text, id;
    size_t offset;
    bool whole;
    while (std::cin >> id >> offset >> whole >> text) {
        int shard = std::stoi(id);
        bool small = text.size() == x.symbols.size();
        if (shard < 0 || !std::ranges::all_of(text, [](char c) { return c >= 'A' && c <= 'Z'; })
            || !(small ? x : y).matches(text)) throw std::invalid_argument("Invalid window");
        (small ? xs : ys)[text].add(text, whole, shard);
    }
    if (!std::cin.eof() || xs.empty() || ys.empty()) throw std::runtime_error("Invalid or incomplete input");
    std::cerr << xs.size() << " distinct short windows, " << ys.size() << " distinct long windows\n";
    std::unordered_map<std::string, std::vector<Entry>> by_special, by_letters;
    for (auto const& [a, frequency] : xs) {
        auto key = project(x, a, shared);
        by_special[key.substr(3)].push_back({a, frequency, key.substr(0, 3)});
        auto sorted = key;
        std::ranges::sort(sorted);
        by_letters[sorted].push_back({a, frequency, key});
    }
    std::ofstream pairs(argv[1]);
    pairs << "short\tlong\twhole\tdiverse\tmissing408\tmissing340\n";
    for (auto const& [b, frequency] : ys) {
        auto key = project(y, b, shared);
        auto bucket = by_special.find(key.substr(3));
        if (bucket != by_special.end()) {
            auto available = placement.masks(b);
            for (auto const& a : bucket->second) {
                placement.each(a.shared, available, [&](size_t i) {
                    auto& assignment = placement.values[i];
                    assignment.counts.add(a.frequency, frequency);
                    if (assignment.signs != "AEM") return;
                    auto left = usage(x, a.text);
                    auto right = usage(y, b, shared);
                    pairs << a.text << '\t' << b << '\t' << (frequency.whole && a.frequency.whole) << '\t'
                          << (frequency.diverse && a.frequency.diverse) << '\t' << deficit(left, right, cap408)
                          << '\t' << deficit(left, right, cap340) << '\n';
                });
            }
        }
        std::ranges::sort(key);
        auto permutation = by_letters.find(key);
        if (permutation != by_letters.end()) {
            auto available = order.masks(b);
            for (auto const& a : permutation->second)
                order.each(a.shared, available, [&](size_t i) { order.values[i].counts.add(a.frequency, frequency); });
        }
    }
    std::cout << "test\tassignment\tdistinct\toccurrences\twhole\tfirst\tsecond\tdiverse\n";
    write_table(placement, "placement", "[z");
    write_table(order, "order", "");
    pairs.close();
    std::cout.flush();
    return !std::cout || !pairs;
}
