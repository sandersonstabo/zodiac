#include "links.hpp"
#include <deque>
#include <iomanip>
#include <iostream>

using namespace emission;

struct Option {
    std::string name;
    Counts capacity;
    double e;
};

int main(int argc,char** argv) {
    if (argc!=7) throw std::invalid_argument("Expected corpus span particles batches groups seed");
    auto span=std::stoi(argv[2]),n=std::stoi(argv[3]),blocks=std::stoi(argv[4]),groups=std::stoi(argv[5]);
    if (n<1 || blocks<1 || groups<2) throw std::invalid_argument("Invalid sample sizes");
    auto model=linkage::model("build/inputs",argv[1],span);
    std::mt19937_64 rng(std::stoull(argv[6]));
    auto data=examples("target",1).front();
    std::vector<Option> choices;
    for (std::string code:{"z408","z340"}) {
        Settings m(code);
        choices.push_back({code,m.capacity,m.solved});
        choices.push_back({code,m.capacity,1});
        if (m.before!=m.solved) choices.push_back({code,m.capacity,m.before});
    }
    std::vector<LinkEstimate> answers(groups*choices.size());
    std::vector<uint64_t> seeds;
    for (size_t i=0;i<answers.size();++i) seeds.push_back(rng());
    #pragma omp parallel
    {
        std::deque<LinkSampler> samplers;
        for (auto const& m:choices) samplers.emplace_back(model,m.capacity,m.e,n,blocks);
        #pragma omp for schedule(dynamic,1)
        for (size_t i=0;i<answers.size();++i)
            answers[i]=samplers[i/groups].compare(data,diagonal::shared,seeds[i]);
    }
    std::cout<<"capacity\terror\tgroup\tweight\tmask\tlabels\tsampled\tintegrated\n"<<std::setprecision(14);
    for (size_t i=0;i<answers.size();++i) {
        auto const& selected=choices[i/groups];
        auto const& answer=answers[i];
        for (unsigned j=0;j<32;++j) {
            std::string labels;
            for (int k=0;k<5;++k) if (j>>k&1) labels+=diagonal::shared[k];
            std::cout<<selected.name<<'\t'<<selected.e<<'\t'<<i%groups<<'\t'<<answer.weight<<'\t'
                     <<j<<'\t'<<labels<<'\t'<<answer.sampled[j]<<'\t';
            if (selected.e==1) std::cout<<answer.integrated[j];
            std::cout<<'\n';
        }
    }
}
