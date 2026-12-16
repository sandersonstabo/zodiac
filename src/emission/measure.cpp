#include "panel.hpp"
#include <iomanip>
#include <deque>
#include <iostream>

using namespace emission;

struct Job {
    Pair data;
    unsigned training,hidden;
    uint64_t seed;
};

int main(int argc,char** argv) {
    if (argc!=8) throw std::invalid_argument("Expected source reference span examples particles batches seed");
    std::string source=argv[1],reference=argv[2];
    auto span=std::stoi(argv[3]),n=std::stoi(argv[4]),particles=std::stoi(argv[5]),batches=std::stoi(argv[6]);
    auto seed=std::stoull(argv[7]);
    if (batches<2 || n<1 || particles<1) throw std::invalid_argument("Invalid sample count");
    auto p=linkage::model("build/inputs",reference,span);
    std::vector<Settings> settings={Settings("z408"),Settings("z340")};
    auto orders=panel();
    std::vector<Job> jobs;
    std::mt19937_64 rng(seed);
    for (std::string code:{"z408","z340","target"}) {
        if (source=="target" ? code!="target" : code=="target") continue;
        if (source=="z408" || source=="z340") {
            if (source!=code) continue;
        } else if (source!="control" && source!="shuffle" && source!="target")
            throw std::invalid_argument("Invalid data source");
        for (auto& example:examples(code,n)) {
            if (source=="shuffle") example=example.shuffled(rng());
            for (unsigned m=0;m<settings.size();++m) {
                for (unsigned i=0;i<orders.size();++i) {
                    jobs.push_back({example.apply(orders[i].inverse()),m,i,rng()});
                    if (source=="target") break;
                }
            }
        }
    }
    std::vector<std::string> output(jobs.size());
    #pragma omp parallel
    {
        std::deque<BatchRun> runs;
        for (auto const& s:settings) runs.emplace_back(p,s,particles);
        #pragma omp for schedule(dynamic,1)
        for (unsigned t=0;t<jobs.size();++t) {
            auto const& j=jobs[t];
            auto& run=runs[j.training];
            auto const& pair=j.data;
            std::ostringstream out;
            out<<std::setprecision(11);
            std::mt19937_64 stream(j.seed);
            for (auto const& rule:orders) {
                auto scores=run.measure(pair,rule,stream(),batches);
                for (unsigned z=0;z<scores.size();++z) {
                    auto const& s=scores[z];
                    out<<pair.cipher<<'\t'<<pair.start<<'\t'<<pair.finish<<'\t'
                       <<(source=="target"?"unknown":orders[j.hidden].name)<<'\t'
                       <<rule.name<<'\t'<<settings[j.training].model<<'\t'
                       <<std::array{"language","uniform","page"}[z]<<'\t'<<s.logMean()<<'\t'
                       <<s.rse()<<'\t'<<s.share()<<'\n';
                }
            }
            output[t]=std::move(out).str();
        }
    }
    std::cout<<"source\tfirst\tsecond\thidden\treading\tcapacity\tschedule\tlog_mean\trelative_se\tmax_share\n";
    for (auto const& line:output) std::cout<<line;
}
