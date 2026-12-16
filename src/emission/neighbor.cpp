#include "neighbor.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Evaluation {
    Pair input;
    unsigned inventory;
    neighbor::Task task;
    uint64_t seed;
};

std::vector<Evaluation> agenda(bool target,uint64_t seed) {
    std::vector<Pair> items;
    if (target) items=examples("target",1);
    else for (auto const& code:{"z408","z340"})
        for (auto const& r:trial::examples(code)) if (r.primary) items.push_back(r.pair);
    std::mt19937_64 stream(seed);
    std::vector<Evaluation> list;
    for (auto const& item:items) {
        for (unsigned i=0;i<2;++i) {
            if (!target && item.cipher==(i==0?"z408":"z340")) continue;
            auto base=stream();
            for (auto& task:neighbor::tasks(item,target)) list.push_back({item,i,std::move(task),base});
        }
    }
    return list;
}

struct Result {
    Batches x,total;
    std::array<Batches,2> split;
    void record(EstimatePair const& r,unsigned i) {
        x.add(std::exp(r.first));
        total.add(std::exp(r.pair));
        split[i%2].add(std::exp(r.pair));
    }
};

void emit(Evaluation const& job,unsigned id,Result const& r) {
    auto const& p=job.input;
    auto code=neighbor::fingerprint(job.task.obs);
    if (!std::isfinite(r.total.logMean()) || !std::isfinite(r.total.rse()) || !std::isfinite(r.x.rse()))
        throw std::runtime_error("Nonfinite likelihood");
    for (auto const& alternative:job.task.alternatives) {
        auto const& s=alternative.site;
        std::cout<<id<<'\t'<<p.cipher<<'\t'<<p.start<<'\t'<<p.finish<<'\t'
                 <<(job.inventory?"z340":"z408")<<'\t'<<job.seed<<'\t'<<s.label()<<'\t';
        for (unsigned i=0;i<s.width();++i) {
            if (i) std::cout<<',';
            std::cout<<s.positions[i]+1;
        }
        std::cout<<'\t'<<alternative.ranks<<'\t'<<code<<'\t'<<r.x.logMean()<<'\t'<<r.x.rse()<<'\t'
                 <<r.total.logMean()<<'\t'<<r.total.rse()<<'\t'<<r.total.share()<<'\t'
                 <<r.split[0].logMean()<<'\t'<<r.split[1].logMean()<<'\n';
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc<7 || argc>8) throw std::invalid_argument("Expected corpus span particles groups seed sample [start]");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc==8?std::stoul(argv[7]):0;
    std::string subset=argv[6];
    if (!n || groups<2 || groups%2 || (subset!="target" && subset!="solved"))
        throw std::invalid_argument("Invalid simulation inputs");
    auto list=agenda(subset=="target",std::stoull(argv[5]));
    if (start>=list.size()) throw std::invalid_argument("Start exceeds task count");
    std::array<Settings,2> settings{Settings("z408"),Settings("z340")};
    if (!start)
        std::cout<<"index\tcode\tstart\tpartner\tinventory\tseed\ttest\tsites\torder\tpattern\tshort_log\tshort_rse\tlog\trse\tpeak\tfirst\tsecond\n";
    std::cout<<std::setprecision(15);
    #pragma omp parallel
    {
        Population<State> particles(n);
        #pragma omp for ordered schedule(dynamic,1)
        for (size_t i=start;i<list.size();++i) {
            auto const& item=list[i];
            auto const& s=settings[item.inventory];
            Kernel kernel(model,s.capacity);
            Wheels pool(s.solved);
            std::mt19937_64 stream(item.seed);
            Result results;
            for (unsigned j=0;j<groups;++j) {
                auto trial=constrained(kernel,pool,particles,item.task.obs,stream(),[](State const&,double){});
                results.record(trial,j);
            }
            #pragma omp ordered
            emit(item,i,results);
        }
    }
}
