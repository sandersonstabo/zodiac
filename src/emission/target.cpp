#include "panel.hpp"
#include "insertion.hpp"
#include <deque>
#include <iostream>
#include <iomanip>
#include <set>

using namespace emission;

struct Experiment {
    std::string segment;
    Pair data;
    Route path;
};

std::vector<Experiment> design() {
    auto pair=examples("target",1).front();
    Pair reversed{"target",pair.y,pair.x,"","",0,0};
    Pair x{"target",pair.x,"","","",0,0},y{"target",pair.y,"","","",0,0};
    std::set<routes::Order> shortPaths,longPaths;
    std::vector<Experiment> rows;
    for (auto const& r:panel()) {
        rows.push_back({"xy",pair,r});
        rows.push_back({"yx",reversed,{r.name,r.y,r.x}});
        if (shortPaths.insert(r.x).second) rows.push_back({"x",x,{r.name,r.x,{}}});
        if (longPaths.insert(r.y).second) rows.push_back({"y",y,{r.name,r.y,{}}});
    }
    return rows;
}

struct Batch {
    size_t model,block,row;
    uint64_t seed;
    std::array<double,3> values{};
};

int main(int argc,char** argv) {
    if (argc<6 || argc>8) throw std::invalid_argument("Expected reference span particles blocks seed [insertion [start]]");
    bool adaptive=argc>=7 && std::string_view(argv[6])=="insertion";
    if (argc>=7 && !adaptive) throw std::invalid_argument("Unknown filter");
    std::string reference=argv[1];
    int span=std::stoi(argv[2]),particles=std::stoi(argv[3]),blocks=std::stoi(argv[4]);
    auto seed=std::stoull(argv[5]);
    if (blocks<2 || particles<1) throw std::invalid_argument("Invalid sizes");
    auto p=linkage::model("build/inputs",reference,span);
    auto rows=design();
    std::vector<Settings> models={Settings("z408"),Settings("z340")};
    std::vector<Batch> work;
    std::mt19937_64 rng(seed);
    for (size_t i=0;i<models.size();++i) for (size_t j=0;j<rows.size();++j)
        for (int b=0;b<blocks;++b) work.push_back({i,size_t(b),j,rng()});
    auto start=argc==8?std::stoull(argv[7]):0;
    if (start>=work.size()) throw std::invalid_argument("Invalid first batch");
    if (!start) std::cout<<"capacity\tsegment\treading\tblock"<<(adaptive?"":"\tlanguage\tuniform")<<"\tpage\n";
    std::cout<<std::setprecision(15);
    auto report=[&](Batch const& r){
        auto const& job=rows[r.row];
        std::cout<<models[r.model].model<<'\t'<<job.segment<<'\t'<<job.path.name<<'\t'<<r.block;
        for (unsigned i=adaptive?2:0;i<3;++i) std::cout<<'\t'<<r.values[i];
        std::cout<<'\n';
        if (r.block%32==31 || r.block+1==size_t(blocks)) std::cout.flush();
    };
    if (adaptive) {
        #pragma omp parallel
        {
            Population<Partial> sample(particles);
            #pragma omp for schedule(dynamic,1) ordered
            for (unsigned i=start;i<work.size();++i) {
                auto& r=work[i];
                auto const& job=rows[r.row];
                auto const& spec=models[r.model];
                Kernel kernel(p,spec.capacity);
                auto obs=job.data.apply(job.path).reading();
                Sequence seq(obs,job.path.x,job.path.y);
                Wheels wheels(spec.before);
                Insertion measure(kernel,seq,wheels);
                r.values[2]=measure.run(sample,obs,r.seed,nullptr).pair;
                #pragma omp ordered
                report(r);
            }
        }
    } else {
        #pragma omp parallel
        {
            std::deque<BatchRun> runs;
            for (auto const& s:models) runs.emplace_back(p,s,particles);
            #pragma omp for schedule(dynamic,1)
            for (unsigned i=0;i<work.size();++i) {
                auto& r=work[i];
                auto const& job=rows[r.row];
                auto result=runs[r.model].measure(job.data,job.path,r.seed,1);
                for (size_t j=0;j<3;++j) r.values[j]=result[j].logMean();
            }
        }
        for (auto const& r:work) report(r);
    }
}
