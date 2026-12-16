#include "search.hpp"
#include "../turns/contest.hpp"
#include <fstream>

int main(int argc,char** argv) {
    using namespace precedence;
    if (argc!=5) throw std::invalid_argument("Expected order, tokens, writer and layout file");
    bool reversed=std::string_view(argv[1])=="reversed";
    if (!reversed && std::string_view(argv[1])!="forward") throw std::invalid_argument("Unknown order");
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    auto plans=layouts(y,reversed);
    auto bases=profiles(x);
    std::vector<Stats> stats(plans.size());
    std::vector<uint8_t> minima(676*bases.size(),7);
    #pragma omp parallel
    {
        std::vector<uint8_t> local(minima);
        #pragma omp for schedule(dynamic,16)
        for (unsigned i=0;i<plans.size();++i) {
            stats[i]=scan(plans[i],bases,x,y,[&](unsigned id,Key const&,unsigned cost) {
                if (local[id]>cost) local[id]=cost;
            });
        }
        #pragma omp critical
        {
            for (unsigned i=0;i<local.size();++i) minima[i]=std::min(local[i],minima[i]);
        }
    }
    std::ofstream out(argv[4]);
    out<<"a\tb\tr\ti\tshared\tspare";
    for (unsigned d=0;d<=2;++d) for (unsigned j=0;j<=6;++j) out<<"\td"<<d<<"s"<<j;
    out<<'\n';
    for (unsigned i=0;i<plans.size();++i) {
        auto const& [a,b,r,t,key]=plans[i];
        out<<numbers[a]<<'\t'<<numbers[b]<<'\t'<<r<<'\t'<<t<<'\t';
        for (char c:shared) out<<(key[c]?key[c]:'?');
        out<<'\t'<<available(key)-8;
        for (auto const& row:stats[i].counts) for (auto n:row) out<<'\t'<<n;
        out<<'\n';
    }
    out.close();
    if (!out) throw std::runtime_error("Output failed");
    auto records=merge(candidates(minima,bases,x));
    std::cerr<<plans.size()<<" layouts and "<<records.size()<<" intended texts\n";
    contest(records,argv[2],argv[3]);
}
