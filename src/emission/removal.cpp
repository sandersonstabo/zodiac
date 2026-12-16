#include "removal.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;
using namespace emission::removal;

struct Job {
    unsigned inventory;
    Selection selection;
    uint64_t seed;
};

std::vector<Job> jobs(uint64_t input) {
    std::mt19937_64 rng(input);
    std::vector<Job> result;
    for (bool details:{true,false}) for (unsigned i=0;i<2;++i) for (unsigned s=32;s--;) {
        for (auto variant:orders) {
            Selection trial{s,std::string(variant)};
            if (trial.details()==details) result.push_back({i,trial,rng()});
        }
    }
    return result;
}

void report(Job const& job,unsigned id,Settings const& setting,Summary const& summary) {
    auto emit=[&](std::string_view kind,auto which,double mass,double se,double a,double b,double peak) {
        std::cout<<id<<'\t'<<setting.model<<'\t'<<job.selection.order<<'\t'<<job.selection.subset<<'\t'
                 <<job.seed<<'\t'<<kind<<'\t'<<which<<'\t'<<mass<<'\t'<<se<<'\t'<<a<<'\t'<<b<<'\t'<<peak<<'\n';
    };
    auto const& [x,total,h,p]=summary;
    emit("log","joint",total.logMean(),total.rse(),h[0].logMean(),h[1].logMean(),total.share());
    emit("log","short",x.logMean(),x.rse(),0.,0.,x.share());
    if (p.empty()) return;
    auto record=[&](std::string_view kind,auto which,unsigned j) {
        auto v=p.at(j);
        emit(kind,which,v.estimate,v.se,v.left,v.right,0.);
    };
    for (unsigned j=0;j<maxCells;++j) for (unsigned k=0;k<26;++k)
        record(std::to_string(j+1),char('A'+k),triples+26*j+k);
    std::vector<unsigned> codes(triples);
    std::iota(codes.begin(),codes.end(),0);
    unsigned n=128;
    std::partial_sort(codes.begin(),codes.begin()+n,codes.end(),[&](auto a,auto b){
        return p[a].estimate==p[b].estimate?a<b:p[a].estimate>p[b].estimate;
    });
    for (unsigned i=0;i<n;++i) record("triple",triple(codes[i]),codes[i]);
    std::array<std::string_view,4> names{"x","y","both","neither"};
    for (unsigned i=0;i<names.size();++i) record("ofthe",names[i],opening+i);
}

int main(int argc,char** argv) {
    if (argc!=6 && argc!=7) throw std::invalid_argument("Expected corpus span particles groups seed [start]");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc==7?std::stoul(argv[6]):0;
    auto tasks=jobs(std::stoull(argv[5]));
    if (!n || groups<2 || groups%2 || start>=tasks.size()) throw std::invalid_argument("Bad simulation settings");
    std::array<Settings,2> settings{Settings("z408"),Settings("z340")};
    auto target=examples("target",1).at(0);
    if (!start)
        std::cout<<"job\tinventory\torder\tsubset\tseed\tfeature\tvalue\tmean\tse\tfirst\tsecond\tpeak\n";
    std::cout<<std::setprecision(14);
    #pragma omp parallel
    {
        Population<State> particles(n);
        #pragma omp for ordered schedule(dynamic,1)
        for (unsigned i=start;i<tasks.size();++i) {
            auto const& job=tasks[i];
            auto const& setting=settings[job.inventory];
            auto data=job.selection.apply(target);
            Kernel kernel(model,setting.capacity);
            Wheels pool(setting.solved);
            std::mt19937_64 random(job.seed);
            std::vector<Block> batches;
            batches.reserve(groups);
            for (unsigned j=0;j<groups;++j) {
                auto& b=batches.emplace_back(job.selection.details());
                auto mass=constrained(kernel,pool,particles,data,random(),[&](State const& s,double weight){
                    b.hist.record(data,s,weight);
                });
                b.both=std::exp(mass.pair);
                b.x=std::exp(mass.first);
            }
            Summary summary(batches);
            #pragma omp ordered
            {
                report(job,i,setting,summary);
                std::cout.flush();
            }
        }
    }
}
