#include "report.hpp"
#include "plant.hpp"

namespace surroundings {
struct Trial {
    std::string source;
    unsigned i,r;
    Window truth,planted,control;
};

void evaluate(Batch const& batch,Distribution& model,std::vector<Trial> const& trials) {
    model.evaluate(batch.registry);
    for (auto const& t:trials) {
        std::cout<<t.source<<'\t'<<t.i<<'\t'<<t.r<<'\t'<<decimal(t.planted.volume);
        print(model.sum(batch,t.truth),19);
        print(model.sum(batch,t.planted),19);
        print(model.sum(batch,t.control),19);
        std::cout<<'\n';
    }
    std::cout.flush();
}
}

int main(int argc,char** argv) {
    using namespace surroundings;
    if (argc!=3) throw std::invalid_argument("Expected inputs and writer file");
    auto model=surroundings::training(argv[1],argv[2]);
    Distribution scorer(model);
    std::vector<Template> layouts;
    for (unsigned r=15;r<=20;++r) layouts.emplace_back(r);
    Random rng(0x37820ced448e7b21ull);
    std::cout<<std::setprecision(16)<<"source\tstart\tr\tvolume";
    for (auto condition:{"truth","planted","shuffled"}) for (auto source:{"book","writer"})
        for (auto mode:{"literal","edited"}) std::cout<<'\t'<<condition<<'_'<<source<<'_'<<mode;
    std::cout<<'\n';
    unsigned count=0;
    while (std::cin) {
        Batch batch;
        std::vector<Trial> rows;
        std::string text,source;
        unsigned i,r;
        while (rows.size()<64 && (std::cin>>source>>i>>r>>text)) {
            auto const& layout=layouts.at(r-15);
            auto t=from(text);
            auto chosen=layout.at(rng.index(layout.volume));
            auto key=conditioned(rng,chosen,t);
            if (transform(chosen,key)!=t) throw std::logic_error("Missed true text");
            auto observed=batch.collect(layout.plan,[&](auto const& put){put(t);});
            auto planted=layout.emit(batch,key);
            auto control=layout.emit(batch,translate(rng));
            rows.push_back({source,i,r,observed,planted,control});
        }
        if (!rows.empty()) {
            batch.registry.close();
            evaluate(batch,scorer,rows);
            count+=rows.size();
            if (count%512==0) std::cerr<<count<<"\n";
        }
    }
    if (!std::cin.eof() || count!=9000) throw std::invalid_argument("Incomplete calibration");
}
