#include "paths.hpp"
#include <bitset>
#include <fstream>
#include <iostream>
#include <sstream>

namespace typos {
using Totals=std::array<uint64_t,7>;
using Pairs=std::bitset<numbers.size()*numbers.size()>;
using Keys=std::bitset<4096>;

struct Row {
    Totals bins{};
    Keys readings{},eligible{};
    Pairs pairs{},tight{};
    void record(unsigned index,unsigned pair,unsigned skips) {
        ++bins.at(skips);
        readings.set(index);
        pairs.set(pair);
        if (skips<=4) {
            eligible.set(index);
            tight.set(pair);
        }
    }
    void merge(Row const& other) {
        for (size_t i=0;i<bins.size();++i) bins[i]+=other.bins[i];
        readings|=other.readings;
        eligible|=other.eligible;
        pairs|=other.pairs;
        tight|=other.tight;
    }
};

struct Group {
    unsigned depth;
    std::string_view reading;
    Op op;
    char block;
    unsigned area;
    auto operator<=>(Group const&) const = default;
};

struct Result {
    std::map<Group,Row> summary;
    std::vector<std::string> cases;
    void merge(Result const& other) {
        for (auto const& [key,row]:other.summary) summary[key].merge(row);
        cases.insert(cases.end(),other.cases.begin(),other.cases.end());
    }
};

constexpr std::string_view initial="IAMNOTONLYMAN";
constexpr std::array<std::string_view,4> trials={initial,"ALFREDENEUMAN","AIMNOTONORMAN","THISISTHEZODIAC"};

void search(std::string_view x,std::string_view y,std::string_view target,bool reverse,
            std::vector<Reading> const& readings,std::ostream& table,std::ostream& detail) {
    if (readings.empty()) return;
    auto wordR=blocks("RADIANS",reverse,true),wordI=blocks("INCHES",reverse,true);
    auto r=positions(y,wordR,false),i=positions(y,wordI,false);
    auto reviseR=positions(y,wordR,true),reviseI=positions(y,wordI,true);
    auto order=reverse?"reversed":"forward";
    auto specific=target==initial;
    Index index(readings);
    Result out;
    #pragma omp parallel
    {
        Result result;
        auto hit=[&](unsigned j,Placed const& a,Placed const& b,unsigned skips){
            auto const& item=readings[j];
            auto const& first=*a.block;
            auto const& second=*b.block;
            auto const& changed=first.action!=Op::none?first:second;
            auto affected=first.action!=Op::none?'R':(second.action!=Op::none?'I':'-');
            Group key{item.distance,specific?std::string_view(item.text):"*",changed.action,affected,changed.areas};
            result.summary[key].record(j,first.index*numbers.size()+second.index,skips);
            if (!specific || (changed.action!=Op::none && skips>4)) return;
            std::ostringstream row;
            row<<order<<'\t'<<item.text<<'\t'<<label(changed.action)<<'\t'<<affected<<'\t'<<zone(changed.areas)
               <<'\t'<<numbers[first.index]<<'\t'<<numbers[second.index]<<'\t'<<a.start+1<<'\t'<<b.start+1
               <<'\t'<<first.text<<'\t'<<second.text<<'\t'<<skips;
            result.cases.push_back(row.str());
        };
        #pragma omp for schedule(dynamic,16) nowait
        for (size_t j=0;j<r.size();++j)
            for (auto const& b:i) join(x,y,readings,index,r[j],b,false,hit);
        #pragma omp for schedule(dynamic,128) nowait
        for (size_t j=0;j<reviseR.size();++j)
            for (auto const& b:i) join(x,y,readings,index,reviseR[j],b,false,hit);
        #pragma omp for schedule(dynamic,128)
        for (size_t j=0;j<reviseI.size();++j)
            for (auto const& b:r) join(x,y,readings,index,reviseI[j],b,true,hit);
        #pragma omp critical
        out.merge(result);
    }
    for (auto const& [key,row]:out.summary) {
        table<<order<<'\t'<<target<<'\t'<<key.depth<<'\t'<<key.reading<<'\t'<<label(key.op)<<'\t'<<key.block<<'\t'
             <<zone(key.area)<<'\t'<<row.readings.count()<<'\t'<<row.eligible.count()<<'\t'<<row.pairs.count()
             <<'\t'<<row.tight.count();
        for (auto count:row.bins) table<<'\t'<<count;
        table<<'\n';
    }
    std::sort(out.cases.begin(),out.cases.end());
    for (auto const& line:out.cases) detail<<line<<'\n';
    std::cerr<<target<<' '<<order<<" groups "<<out.summary.size()<<" details "<<out.cases.size()<<'\n';
}
}

int main(int argc,char** argv) {
    using namespace typos;
    using namespace turns;
    if (argc!=4) throw std::invalid_argument("Expected paths, outcomes and examples tables");
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    std::ofstream paths(argv[1]),outcomes(argv[2]),details(argv[3]);
    paths<<"target\treading\tdistance\tways\n";
    outcomes<<"order\ttarget\tdistance\treading\toperation\tblock\tzone\treadings\twithin4\tpairs\tpairs4"
               "\tzero\tone\ttwo\tthree\tfour\tfive\tmore\n";
    details<<"order\treading\toperation\tblock\tzone\tnumberR\tnumberI\tstartR\tstartI\ttextR\ttextI\tskipCap6\n";
    for (auto target:trials) {
        auto options=nearby(x,target);
        for (auto const& item:options) {
            paths<<target<<'\t'<<item.text<<'\t'<<item.distance<<'\t';
            bool first=true;
            for (auto [a,b]:item.paths) {
                if (!first) paths<<',';
                first=false;
                paths<<label(a);
                if (b!=Op::none) paths<<'+'<<label(b);
            }
            paths<<'\n';
        }
        for (auto order:{false,true}) search(x,y,target,order,options,outcomes,details);
    }
    paths.close();
    outcomes.close();
    details.close();
    if (!paths || !outcomes || !details) throw std::runtime_error("Failed to write edit results");
}
