#include "ordering.hpp"
#include "panel.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;
using namespace emission::ordering;

std::ostream& operator<<(std::ostream& out,Features const& f) {
    out<<f.fh<<'\t'<<f.fth;
    for (auto x:f.phrase) out<<'\t'<<x;
    return out;
}

std::ostream& operator<<(std::ostream& out,Result const& row) {
    out<<row.positive<<'\t'<<row.total<<'\t'<<row.fh<<'\t'<<row.fth<<'\t'<<row.xWithFth<<'\t'<<row.xWithFthe
       <<'\t'<<row.y;
    for (auto x:row.xs) out<<'\t'<<x;
    for (auto x:row.paired) out<<'\t'<<x;
    return out;
}

int main(int argc,char** argv) {
    if (argc<7 || argc>9 || (argc==9 && std::string_view(argv[8])!="paired"))
        throw std::invalid_argument("Expected corpus span particles draws groups seed [start [paired]]");
    unsigned count=argc==9?2:1;
    unsigned span=std::stoul(argv[2]),n=std::stoul(argv[3]),draws=std::stoul(argv[4]),groups=std::stoul(argv[5]);
    unsigned start=argc>=8?std::stoul(argv[7]):0;
    if (span<1 || span>5 || !n || draws>n || groups<4 || groups%2 || start>=groups*2)
        throw std::invalid_argument("Invalid sample settings");
    auto language=linkage::model("build/inputs",argv[1],span);
    auto y=Observation(read_pattern("z32").symbols,"");
    std::vector<LetterTensor> tensors;
    std::vector<std::vector<double>> priors;
    std::vector<double> weights;
    for (unsigned i=0;i<count;++i) {
        tensors.emplace_back(language,i?Tail::exchanged:Tail::printed);
        priors.push_back(tensors.back().table());
        weights.push_back(std::accumulate(priors.back().begin(),priors.back().end(),0.));
    }
    auto mixture=priors.front();
    if (count==2) {
        for (unsigned i=0;i<mixture.size();++i) mixture[i]=(mixture[i]+priors.back()[i])*.5;
    }
    mixture=symmetrize(26,mixture);
    auto alignments=orders();
    double x=std::accumulate(weights.begin(),weights.end(),0.)/count;
    double error=std::abs(std::accumulate(mixture.begin(),mixture.end(),0.)/x-1);
    if (error>1.e-9) throw std::invalid_argument("Unbalanced permutation mixture");
    std::cerr<<std::setprecision(14)<<"x "<<x<<" difference "<<error<<'\n';
    std::mt19937_64 stream(std::stoull(argv[6]));
    if (!start)
        std::cout<<(count==2?"variant\t":"")<<"capacity\tblock\torder\tx\ty\tproposal\tbase_fh\tbase_fth\tbase_of\tbase_on\tbase_in"
                   "\tpositive\ttotal\tx_fh\tx_fth\tof_fth\tof_fthe\ty_fh\ty_fth\ty_of\ty_on\ty_in"
                   "\tx_of\tx_on\tx_in\tboth_of\tboth_on\tboth_in\n";
    std::cout<<std::setprecision(13);
    unsigned skipped=0;
    for (const std::string inventory:{"z408","z340"}) {
        Settings spec(inventory);
        Kernel kernel(language,spec.capacity);
        std::vector<uint64_t> seeds(groups);
        for (auto& s:seeds) s=stream();
        unsigned begin=std::max(start,skipped)-skipped;
        skipped+=groups;
        if (begin>=groups) continue;
        Coordinate proposal(26,spec.capacity,mixture);
        #pragma omp parallel
        {
            Filter base(kernel,n);
            Population<Tagged> particles(n);
            #pragma omp for schedule(dynamic,1) ordered
            for (unsigned j=begin;j<groups;++j) {
                std::mt19937_64 generator(seeds[j]);
                Wheels wheels(spec.solved);
                Features features;
                double alone=std::exp(base.run(wheels,y,generator(),[&](State const& s,double p) {
                    features.add(window(s,y),p);
                }).first);
                std::vector<Result> rows(alignments.size()*count);
                Strata strata(draws,generator());
                double mass=proposal.run(kernel,particles,wheels,y,generator(),[&](Tagged const& s,double p) {
                    double sample=strata.sample(p);
                    if (!sample) return;
                    double mean=mixture[s.branch];
                    if (!(mean>0)) throw std::runtime_error("Unreachable branch");
                    double scale=sample/mean;
                    auto values=decode(26,s.branch);
                    auto a=freeSlots(s,wheels,26);
                    auto word=window(s,y);
                    for (unsigned r=0;r<alignments.size();++r) {
                        auto key=alignments[r].assign(values);
                        for (unsigned i=0;i<count;++i)
                            rows[i*alignments.size()+r].add(tensors[i],key,a,word,priors[i][number(26,key)],scale);
                    }
                });
                strata.verify();
                double positive=0,total=0;
                for (auto const& r:rows) {
                    positive+=r.positive;
                    total+=r.total;
                }
                if (std::abs(positive/rows.size()-1)>1.e-10 || total>positive*1.00000001 || !(total>0))
                    throw std::runtime_error("Inconsistent terminal weights");
                #pragma omp ordered
                {
                    for (unsigned i=0;i<count;++i) {
                        for (unsigned r=0;r<alignments.size();++r) {
                            if (count==2) std::cout<<(i?"132\t":"123\t");
                            std::cout<<inventory<<'\t'<<j<<'\t'<<alignments[r].name<<'\t'<<weights[i]<<'\t'
                                     <<alone<<'\t'<<mass<<'\t'<<features<<'\t'<<rows[i*alignments.size()+r]<<'\n';
                        }
                    }
                    std::cout.flush();
                }
            }
        }
    }
}
