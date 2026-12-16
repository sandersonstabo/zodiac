#include "repairs.hpp"
#include <filesystem>
#include <iostream>
#include <map>

namespace attestation::positions {
using Path = std::filesystem::path;

struct Counts {
    std::array<uint32_t,128> byRow{};
    std::array<std::array<uint32_t,129>,4> dist{};

    void add(Bits mask, std::vector<Bits> const& same, Bits drop, Bits replace) {
        ++dist[0][weight(mask)];
        ++dist[1][weight(mask & drop)];
        ++dist[2][weight(mask & replace)];
        Bits pending = mask;
        int distinct = 0;
        while (pending) {
            pending &= ~same[bottom(pending)];
            ++distinct;
        }
        ++dist[3][distinct];
        while (mask) {
            ++byRow[bottom(mask)];
            mask &= mask-1;
        }
    }
};

void scan(Path const& table, Path const& out) {
    std::ifstream in(table);
    Repairs model(in);
    std::map<std::string,Bits> duplicate;
    Bits drop = 0, replace = 0;
    for (size_t i = 0; i < model.rows.size(); ++i) {
        auto const& r = model.rows[i];
        auto b = Bits(1) << i;
        duplicate[r.text] |= b;
        if (r.action == "drop") drop |= b;
        if (r.action == "replace") replace |= b;
    }
    std::vector<Bits> same;
    for (auto const& r : model.rows) same.push_back(duplicate.at(r.text));
    std::array<std::array<Counts,2>,5> data{};
    placements([&](Sites const& key, auto each) {
        auto mask = model.classify(key);
        each([&](int g) {
            for (size_t j = 0; j < 2; ++j) data[g][j].add(mask[j],same,drop,replace);
        });
    });
    std::filesystem::create_directories(out);
    std::ofstream layout(out/"positions.tsv"), entries(out/"carriers.tsv");
    layout << "group\tsimple\tmeasure\thits\tassignments\n";
    entries << "group\tsimple\taction\tsite\tglyph\tsigns\ty\tassignments\n";
    std::array<std::string_view,4> measures{"all","drop","replace","distinct"};
    for (size_t g = 0; g < groups.size(); ++g) for (size_t j = 0; j < 2; ++j) {
        auto const& t = data[g][j];
        for (size_t k = 0; k < measures.size(); ++k)
            for (size_t n = 0; n < t.dist[k].size(); ++n) if (t.dist[k][n])
                layout << groups[g] << '\t' << j << '\t' << measures[k] << '\t' << n << '\t' << t.dist[k][n] << '\n';
        for (size_t i = 0; i < model.rows.size(); ++i) {
            auto const& r = model.rows[i];
            entries << groups[g] << '\t' << j << '\t' << r.action << '\t' << r.site << '\t' << r.glyph
                    << '\t' << r.signsY << '\t' << r.text << '\t' << t.byRow[i] << '\n';
        }
    }
    if (!layout.flush() || !entries.flush()) throw std::runtime_error("Incomplete control tables");
}
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Expected repairs table and output directory\n";
        return 1;
    }
    attestation::positions::scan(argv[1],argv[2]);
}
