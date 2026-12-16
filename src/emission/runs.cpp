#include "runs.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;
using namespace emission::runs;

struct Job {
    unsigned setting;
    std::string_view variant;
    uint64_t seed;
};

void report(unsigned i,Job const& job,Settings const& setting,Summary const& summary) {
    auto write=[&](std::string_view event,auto value,unsigned x,unsigned y,runs::Estimate const& e) {
        std::cout<<i<<'\t'<<setting.model<<'\t'<<job.variant<<'\t'<<job.seed<<'\t'<<event<<'\t'
                 <<value<<'\t'<<x<<'\t'<<y<<'\t'<<e.mean<<'\t'<<e.se<<'\t'<<e.first<<'\t'
                 <<e.second<<'\t'<<e.peak<<'\n';
    };
    auto& t=summary.total;
    write("log","joint",0,0,{t.logMean(),t.rse(),summary.halves[0].logMean(),summary.halves[1].logMean(),t.share()});
    for (unsigned n=0;n<=13;++n)
        write("longest",n,0,0,summary.measure([&](Block const& b){return b.align.longest[n];}));
    for (unsigned n=2;n<=13;++n) for (unsigned x=0;x+n<=13;++x) for (unsigned y=0;y+n<=32;++y)
        write("run",n,x+1,y+1,summary.measure([&](Block const& b){return b.align.runs[index(x,y,n)];}));
    for (unsigned j=0;j<64;++j) {
        write("exact",j,0,0,summary.measure([&](Block const& b){return b.patterns[j];}));
        write("include",j,0,0,summary.measure([&](Block const& b){return b.include[j];}));
    }
    for (unsigned j=0;j<4;++j)
        write("phrase",j,1,26,summary.measure([&](Block const& b){return b.phrase[j];}));
    for (unsigned code:summary.leading(64)) {
        write("word",decode(code),10,7,summary.measure([&](Block const& b){
            auto it=b.words.find(code);
            return it==b.words.end()?0:it->second;
        }));
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc!=6 && argc!=7) throw std::invalid_argument("Expected corpus span particles groups seed [start]");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc==7?std::stoul(argv[6]):0;
    std::mt19937_64 seeds(std::stoull(argv[5]));
    std::vector<Job> tasks;
    for (auto name:variants) for (unsigned setting=0;setting<2;++setting)
        tasks.push_back({setting,name,seeds()});
    if (!n || groups<2 || groups%2 || start>=tasks.size()) throw std::invalid_argument("Invalid sample size");
    std::array<Settings,2> settings{Settings("z408"),Settings("z340")};
    auto target=examples("target",1).front();
    if (!start)
        std::cout<<"job\tinventory\tvariant\tseed\tevent\tvalue\tx\ty\tmean\tse\tfirst\tsecond\tpeak\n";
    std::cout<<std::setprecision(14);
    #pragma omp parallel
    {
        Population<State> particles(n);
        #pragma omp for ordered schedule(dynamic,1)
        for (unsigned i=start;i<tasks.size();++i) {
            auto const& job=tasks[i];
            auto const& setting=settings[job.setting];
            auto data=reading(target,job.variant);
            Labels labels(data);
            Kernel kernel(model,setting.capacity);
            Wheels pool(setting.solved);
            std::mt19937_64 random(job.seed);
            Summary summary(groups);
            for (auto& b:summary.blocks) {
                auto mass=constrained(kernel,pool,particles,data,random(),[&](State const& s,double weight){
                    b.record(labels,s,weight);
                });
                b.joint=std::exp(mass.pair);
            }
            summary.finish();
            #pragma omp ordered
            report(i,job,setting,summary);
        }
    }
}
