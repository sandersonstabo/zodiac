#include "diagnosis.hpp"
#include "../reading.hpp"
#include <filesystem>
#include <iostream>
#include <sstream>

namespace attestation::diagnosis {
struct Profile {
    std::array<unsigned,128> counts{};
    uint32_t distance = 0;
    unsigned distinct = 0;

    Profile(std::string_view signs, bool first) {
        for (char c : signs) if (counts.at(c)++ == 0) ++distinct;
        auto sorted = counts;
        std::ranges::sort(sorted,std::greater<>());
        for (unsigned i = 0; i < sorted.size(); ++i) {
            int goal = first ? int(i<8)+int(i<4)+int(i==0) : int(i<29)+int(i<3);
            distance += std::abs(goal-int(sorted[i]));
        }
        distance /= 2;
    }
};

void emit(std::ostream& out, Cuts const& c) {
    out << '\t' << std::popcount(c.positions) << '\t' << c.distinct << '\t' << c.repeated << '\t';
    if (!c.positions) out << '-';
    auto bits = c.positions;
    while (bits) {
        out << std::countr_zero(bits)+1;
        bits &= bits-1;
        if (bits) out << ',';
    }
}

void sample(std::ostream& out, std::string_view name, std::string_view text, Key const& key) {
    std::vector<Profile> columns;
    for (size_t j = 0; j+32 <= text.size(); ++j) columns.emplace_back(text.substr(j,32),false);
    std::vector<std::string> records(text.size()-12);
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i = 0; i < records.size(); ++i) {
        auto x = text.substr(i,13);
        Profile a(x,true);
        auto letters = Pattern(x).distinct;
        std::ostringstream s;
        for (size_t j = 0; j < columns.size(); ++j) {
            if (i+13 > j && j+32 > i) continue;
            auto const& b = columns[j];
            unsigned common = 0, single = 0, singleX = 0, doubleX = 0;
            for (char c : letters) if (b.counts[c]) {
                ++common;
                single += b.counts[c] == 1;
                singleX += a.counts[c] == 1;
                doubleX += a.counts[c] == 2;
            }
            if (common != 5) continue;
            auto report = diagnose(key,x,text.substr(j,32));
            s << name << '\t' << i+1 << '\t' << j+1 << '\t' << a.distinct << '\t' << b.distinct
              << '\t' << a.distance << '\t' << b.distance << '\t' << single << '\t' << singleX << '\t' << doubleX
              << '\t' << (report.errors.empty() ? "-" : report.errors);
            emit(s,report.shortCuts);
            emit(s,report.longCuts);
            for (auto const& d : report.inserted)
                s << '\t' << d.total << '\t' << d.visible << '\t' << d.unique << '\t' << d.position << '\t' << d.choices;
            s << '\n';
        }
        records[i] = std::move(s).str();
    }
    for (auto const& s : records) out << s;
}

void compare(std::filesystem::path const& path) {
    std::filesystem::create_directories(path);
    std::ofstream out(path/"controls.tsv");
    out << "source\tx\ty\tnx\tny\tdx\tdy\tsingleY\tsingleX\tdoubleX\terrors";
    for (char c : {'x','y'}) for (auto field : {"Cuts","Strings","Repeated","Sites"}) out << '\t' << c << field;
    for (auto prefix : {"one","more"}) for (auto field : {"Total","Visible","Unique","Position","Choices"})
        out << '\t' << prefix << field;
    out << '\n';
    for (std::string code : {"z408","z340"}) {
        auto raw = read_pattern(code).symbols;
        if (code == "z408") raw.resize(390);
        Solution source(code);
        Key key{};
        for (char c : raw) key[c] = source.assignment(c);
        sample(out,code,in_order(raw,reading_order(code)),key);
        if (code == "z340") sample(out,"printed",raw,key);
    }
    if (!out.flush()) throw std::runtime_error("Incomplete diagnosis");
}
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Expected output directory\n";
        return 1;
    }
    attestation::diagnosis::compare(argv[1]);
}
