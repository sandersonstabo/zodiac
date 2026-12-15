#include "profile.hpp"
#include "../language.hpp"
#include <iostream>
#include <unordered_set>

namespace exhaustive {
struct Census {
    uint64_t windows{}, encodable{}, compatible{}, repeated{}, eight{}, eight_or_fewer{}, same{}, triple{},
        same_triple{}, exact{}, overlaps{}, duplicates{}, samples{};

    void print(std::ostream& out, std::string_view origin, std::string_view profile) const {
        out << origin << '\t' << profile;
        for (auto n : {windows,encodable,compatible,repeated,eight,eight_or_fewer,same,triple,same_triple,
                       exact,overlaps,duplicates,samples}) out << '\t' << n;
        out << '\n';
    }
};

struct Selection {
    std::string profile;
    Letters capacity;
    std::string wanted = labels(read_pattern("z13").symbols);
    std::unordered_set<std::string> seen;

    explicit Selection(std::string const& name) : profile(name), capacity(Solution(name).capacity) {}

    void inspect(Census& census, std::string_view origin, size_t document,
                 std::string_view text, std::string_view signs, std::ostream& out) {
        size_t next = 0;
        Sequence code;
        for (size_t i = 0; i + width <= text.size(); ++i) {
            ++census.windows;
            auto word = text.substr(i, width);
            auto size = encrypt(word, capacity, code);
            if (!size) continue;
            ++census.encodable;
            if (!signs.empty() && labels(signs.substr(i,width)) != encode(code)) continue;
            ++census.compatible;
            census.eight += *size == 8;
            census.eight_or_fewer += *size <= 8;
            census.triple += spaced(code);
            bool repeat = *size < width;
            bool match = *size == 8 && multiplicities(code);
            census.repeated += repeat;
            if (match) {
                ++census.same;
                census.same_triple += spaced(code);
                census.exact += encode(code) == wanted;
            }
            if (signs.empty() ? !match : (!repeat || *size < 5)) continue;
            if (i < next) {
                ++census.overlaps;
                continue;
            }
            if (signs.empty()) {
                if (seen.size() >= 20) continue;
                if (!seen.insert(std::string(word)).second) {
                    ++census.duplicates;
                    continue;
                }
            } else if (census.samples >= 24) continue;
            auto key = encode(code);
            auto shown = signs.empty() ? std::string(width, '.') : hidden(word, key, 5);
            Sample{std::string(origin),profile,document,i+1,key,shown,std::string(word)}.print(out);
            ++census.samples;
            next = i + width;
        }
    }

    void collect(language::Path const& inputs, std::ostream& report, std::ostream& out) {
        Census solved;
        auto order = reading_order(profile);
        auto cipher = in_order(read_pattern(profile).symbols.substr(0,order.size()),order);
        auto text = Solution(profile).decode(cipher);
        inspect(solved, "known", 1, text, cipher, out);
        solved.print(report,"known",profile);
        Census brown;
        auto dir = inputs / "brown";
        std::ifstream list(dir / "cats.txt");
        std::string name, category;
        size_t id = 0;
        while (list >> name >> category) {
            if (++id % 5 == 0) inspect(brown,"brown",id,language::document(dir / name, true),"",out);
        }
        if (id != 500 || !list.eof()) throw std::runtime_error("Incomplete Brown corpus");
        brown.print(report,"brown",profile);
        Census books;
        std::ifstream corpus(inputs / "general.txt");
        std::string line;
        id = 0;
        while (std::getline(corpus,line)) {
            if (id % 97 == 0) inspect(books,"books",id+1,line,"",out);
            ++id;
        }
        if (id != 1244 || !corpus.eof()) throw std::runtime_error("Incomplete book corpus");
        books.print(report,"books",profile);
    }
};
}

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("Expected input directory and census filename");
    std::ofstream report(argv[2]);
    if (!report) throw std::runtime_error("Missing census destination");
    report << "source\tprofile\twindows\tencodable\tcompatible\trepeated\teight\tat_most_eight"
              "\tmultiplicities\tcircles\tboth\texact\toverlaps\tduplicates\tsamples\n";
    std::cout << "source\tprofile\tdocument\tstart\tcode\tshown\tliteral\n";
    for (auto profile : {"z408","z340"}) exhaustive::Selection(profile).collect(argv[1],report,std::cout);
    return report && std::cout ? 0 : 2;
}
