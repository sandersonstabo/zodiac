#include "merge.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Tasks {
    unsigned group;
    uint64_t seed;
    Equality out;
};

int main(int argc,char** argv) {
    if (argc!=8 && argc!=9)
        throw std::invalid_argument("Expected reference span route particles batches groups seed [insertion]");
    bool adaptive=argc==9 && std::string_view(argv[8])=="insertion";
    if (argc==9 && !adaptive) throw std::invalid_argument("Unknown filter");
    auto span=std::stoi(argv[2]),n=std::stoi(argv[4]),blocks=std::stoi(argv[5]),groups=std::stoi(argv[6]);
    if (n<1 || blocks<1 || groups<2) throw std::invalid_argument("Invalid sample sizes");
    auto model=linkage::model("build/inputs",argv[1],span);
    auto data=examples("target",1).front();
    std::mt19937_64 rng(std::stoull(argv[7]));
    std::string selection=argv[3];
    if (selection!="all" && std::ranges::none_of(panel(),[&](auto const& p){return p.name==selection;}))
        throw std::invalid_argument("Unknown reading order");
    std::cout<<"capacity\tschedule\treading\tgroup\tx\ty\tpositive\texact\thits\n"<<std::setprecision(15);
    for (auto const& r:panel()) {
        Single left(data.x,r.x,diagonal::shared),right(data.y,r.y,diagonal::shared);
        for (auto s:comparison()) {
            if (adaptive) {
                if (s.method!=Operation::page) continue;
                s.method=Operation::insertion;
            } else if (r.name=="printed" && s.method==Operation::page && s.code=="z408") continue;
            std::vector<Tasks> work;
            for (int j=0;j<groups;++j) work.push_back({unsigned(j),rng(),{}});
            if (selection!="all" && selection!=r.name) continue;
            #pragma omp parallel
            {
                Merger runner(model,s,n,blocks);
                #pragma omp for schedule(dynamic,1)
                for (int j=0;j<groups;++j) work[j].out=runner.run(left,right,work[j].seed);
            }
            auto tag=s.method==Operation::reading?"language":s.method==Operation::integrated?"uniform":"page";
            for (auto const& job:work) {
                auto const& m=job.out;
                std::cout<<s.code<<'\t'<<tag<<'\t'<<r.name<<'\t'<<job.group<<'\t'<<m.x<<'\t'<<m.y<<'\t'
                         <<m.positive<<'\t'<<m.exact<<'\t'<<m.hits<<'\n';
            }
            std::cout.flush();
        }
    }
}
