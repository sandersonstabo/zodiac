#include "occupancy.hpp"
#include "boundary.hpp"
#include "sparse.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

CountsOfUses plaintext(linkage::Model const& model,unsigned modulus,Stream& rng) {
    CountsOfUses uses;
    unsigned context=0;
    for (unsigned i=0;i<13;++i) {
        auto const* p=model.probabilities[std::min(unsigned(model.degree),i+1)].data()+26*context;
        auto u=rng.unit();
        unsigned a=0;
        while (a<25 && (u-=p[a])>0) ++a;
        uses.enter(a);
        context=(26*context+a)%modulus;
    }
    return uses;
}

ShapeRates simulate(CountsOfUses const& uses,Spec const& spec,double q,Stream& rng) {
    unsigned n=uses.size,d=0,t=0;
    bool big=false;
    for (unsigned i=0;i<uses.size;++i) {
        unsigned a=uses.names[i],h=uses.times[a],m=spec.capacity[a];
        if (h==1) continue;
        if (m==1 || rng.unit()<q) {
            d+=h==2;
            t+=h==3;
            big|=h>3;
            continue;
        }
        unsigned s=0;
        std::array<uint8_t,limit> counts{1};
        for (unsigned j=1;j<h;++j) {
            s=rng.unit()<spec.error?unsigned(rng.unit()*m):(s+1)%m;
            if (!counts[s]++) ++n;
        }
        for (unsigned j=0;j<m;++j) {
            d+=counts[j]==2;
            t+=counts[j]==3;
            big|=counts[j]>3;
        }
    }
    return {double(n==8),double(n==8 && d==3 && t==1 && !big)};
}

struct Observed {
    std::unordered_map<uint64_t,unsigned> frequency;
    ShapeRates raw,flat,one;
};

int main(int argc,char** argv) {
    if (argc!=7) throw std::invalid_argument("Expected reference span context messages batches seed");
    int span=std::stoi(argv[2]);
    std::string context=argv[3];
    if (context!="reset" && !(span==5 && context=="after")) throw std::invalid_argument("Invalid context");
    auto samples=std::stoul(argv[4]),batches=std::stoul(argv[5]);
    if (!samples || samples>100000000 || batches<2) throw std::invalid_argument("Invalid sample count");
    auto p=context=="reset"?linkage::model("build/inputs",argv[1],span):Training("build/inputs",argv[1]).fitted(true);
    unsigned modulus=linkage::cells(26,span-1);
    auto settings=comparison();
    std::erase_if(settings,[](Spec const& s){return s.code=="z408" && s.method==Operation::page;});
    std::vector<Occupancy> wheels;
    for (auto const& s:settings) wheels.emplace_back(s.error);
    std::vector<uint64_t> seeds(batches);
    std::mt19937_64 generator(std::stoull(argv[6]));
    for (auto& k:seeds) k=generator();
    std::cout<<"capacity\terror\tblock\tq\teight\tprofile\tobserved_eight\tobserved_profile\n";
    #pragma omp parallel for schedule(dynamic,1) ordered
    for (unsigned b=0;b<batches;++b) {
        Stream rng(seeds[b]);
        std::vector<Observed> table(settings.size());
        for (unsigned trial=0;trial<samples;++trial) {
            auto uses=plaintext(p,modulus,rng);
            uint64_t key=0;
            for (unsigned i=0;i<settings.size();++i) {
                auto const& s=settings[i];
                auto& row=table[i];
                if (!i || s.code!=settings[i-1].code) key=uses.signature(s.capacity);
                ++row.frequency[key];
                row.raw.contribute(simulate(uses,s,0,rng),1);
                row.flat.contribute(simulate(uses,s,rng.unit(),rng),1);
                row.one.contribute(simulate(uses,s,1,rng),1);
            }
        }
        std::ostringstream output;
        output<<std::setprecision(14);
        for (unsigned i=0;i<settings.size();++i) {
            auto const& stats=table[i];
            auto write=[&](std::string const& q,ShapeRates rate,ShapeRates const* raw) {
                output<<settings[i].code<<'\t'<<settings[i].error<<'\t'<<b<<'\t'<<q<<'\t'
                      <<rate.eight<<'\t'<<rate.profile<<'\t';
                if (raw) output<<raw->eight/samples<<'\t'<<raw->profile/samples;
                else output<<'\t';
                output<<'\n';
            };
            ShapeRates mix;
            for (unsigned j=0;j<knots.size();++j) {
                ShapeRates rate;
                for (auto const& [key,count]:stats.frequency)
                    rate.contribute(wheels[i].evaluate(key,knots[j]/8.),double(count)/samples);
                mix.contribute(rate,double(weights[j])/denominator);
                write(std::to_string(knots[j])+"/8",rate,j==0?&stats.raw:j==knots.size()-1?&stats.one:nullptr);
            }
            write("flat",mix,&stats.flat);
        }
        #pragma omp ordered
        {
            std::cout<<output.str()<<std::flush;
        }
    }
}
