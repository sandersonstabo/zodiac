#include "transfer.hpp"
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

namespace attestation::transfer {
using Folder=std::filesystem::path;
inline constexpr std::array<View,4> modes{"printedX","projectedX","both","robust"};
inline constexpr std::array<View,3> metrics{"cases","readings","routes"};

struct Counts {
    std::array<std::array<std::array<std::array<unsigned,129>,3>,4>,5> counts{};
    std::array<std::array<std::array<unsigned,64>,4>,5> carriers{};

    void add(int group,int mode,Bits active,Cases const& t) {
        uint64_t words=0,orders=0;
        int cases=0;
        each(active,[&](int i) {
            words|=t.byWord[i];
            orders|=t.byRoute[i];
            ++cases;
        });
        auto& row=counts[group][mode];
        ++row[0][cases];
        ++row[1][std::popcount(words)];
        ++row[2][std::popcount(orders)];
        for (;words;words&=words-1) ++carriers[group][mode][std::countr_zero(words)];
    }

    void save(Folder const& out,Cases const& table) const {
        std::ofstream a(out/"positions.tsv"),b(out/"carriers.tsv");
        a<<"group\tmode\tmetric\tcount\tlayouts\n";
        b<<"group\tmode\treading\tlayouts\n";
        for (size_t g=0;g<counts.size();++g)
            for (size_t m=0;m<modes.size();++m) {
                for (size_t j=0;j<metrics.size();++j)
                    for (size_t i=0;i<counts[g][m][j].size();++i) if (auto n=counts[g][m][j][i])
                        a<<positions::groups[g]<<'\t'<<modes[m]<<'\t'<<metrics[j]<<'\t'<<i<<'\t'<<n<<'\n';
                for (size_t i=0;i<table.words.size();++i)
                    b<<positions::groups[g]<<'\t'<<modes[m]<<'\t'<<table.words[i]<<'\t'<<carriers[g][m][i]<<'\n';
            }
        if (!a.flush() || !b.flush()) throw std::runtime_error("Incomplete position comparison");
    }
};

void scan(Folder const& input,Folder const& out) {
    std::ifstream data(input);
    std::string line,role,u,w,printed,x,z,fail,a,b,c,d;
    Cases t;
    if (!std::getline(data,line) || !line.starts_with("role\torder\treading\tkey\t"))
        throw std::runtime_error("Missing projected readings");
    while (std::getline(data,line)) {
        std::istringstream fields(line);
        if (!(fields>>role>>u>>w>>printed>>x>>z>>fail>>a>>b>>c>>d))
            throw std::invalid_argument("Malformed transfer entry");
        auto n=t.seen.size();
        t.add(u,w,printed);
        if ((fail=="-")!=(n<t.seen.size())) throw std::logic_error("Rotation mismatch");
        if (fail!="-") continue;
        auto check=t.outcomes(positions::actual);
        auto bit=Bits(1)<<n;
        if (bool(check[0]&bit)!=(a=="-") || bool(check[1]&bit)!=(b=="-") ||
            bool(t.ink.compatible(positions::actual,original,bit))!=(d=="-"))
            throw std::logic_error("Joint rotation mismatch");
    }
    if (!data.eof() || t.seen.empty()) throw std::runtime_error("No cases");
    std::cout<<t.seen.size()<<" eligible cases, "<<t.words.size()<<" readings\n";
    Counts results;
    positions::placements([&](Sites p,auto membership) {
        auto sets=t.outcomes(p);
        membership([&](int group) {
            for (int m=0;m<4;++m) results.add(group,m,sets[m],t);
        });
    });
    std::filesystem::create_directories(out);
    results.save(out,t);
}
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    attestation::transfer::scan(argv[1],argv[2]);
}
