#include "trigrams.hpp"
#include "boundary.hpp"
#include <optional>
#include <iostream>
#include <iomanip>

using namespace emission;

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) throw std::invalid_argument("Expected reference span [word]");
    auto span=std::stoi(argv[2]);
    bool word=argc==4;
    if (word && (std::string_view(argv[3])!="word" || span!=5))
        throw std::invalid_argument("Word conditioning uses span five");
    auto reference=std::string(argv[1])+std::to_string(span);
    std::optional<Training> train;
    if (word) train.emplace("build/inputs",argv[1]);
    auto model=word?train->fitted(false):linkage::model("build/inputs",argv[1],span);
    std::optional<linkage::Model> alternate;
    if (word) alternate.emplace(train->fitted(true));
    train.reset();
    auto cipher=read_pattern("z13").symbols;
    auto words=vocabulary("build/inputs/brown",128);
    for (auto token:{"NOT","MAN"}) if (std::ranges::find(words,token)==words.end())
        throw std::invalid_argument("Target is outside comparison set");
    auto options=comparison();
    std::erase_if(options,[](Spec const& s){return s.code=="z408" && s.method==Operation::page;});
    auto const& conditioned=word?*alternate:model;
    auto prefix=word?"":"MYNAMEIS";
    Factorization reset(model,cipher,"ANz0MK","E["),cue(conditioned,cipher,"ANz0MK","E[",prefix);
    auto base=Bridge(model,words).prior(""),context=Bridge(conditioned,words).prior(prefix);
    std::vector<WheelTable> wheels;
    for (auto const& spec:options) wheels.emplace_back(reset,spec.capacity,spec.error);
    auto left=word?"start":"reset",right=word?"after":"cue";
    std::cout<<"reference\tcapacity\terror\tfirst\tlast\t"<<left<<"_prior\t"<<right
             <<"_prior\t"<<left<<"_mass\t"<<right<<"_mass\t"<<left<<"_best\t"<<left
             <<"_peak\t"<<left<<"_sq\t"<<right<<"_best\t"<<right<<"_peak\t"<<right<<"_sq\n"<<std::setprecision(16);
    std::cerr<<"reference\tcapacity\terror\te\thook\t"<<left<<'\t'<<right<<'\n'<<std::setprecision(16);
    for (unsigned cell=0;cell<base.size();++cell) {
        auto const& x=words[cell/words.size()];
        auto const& y=words[cell%words.size()];
        FixedPair pair(x,y);
        auto none=reset.evaluate(pair.key),with=cue.evaluate(pair.key);
        for (size_t i=0;i<wheels.size();++i) {
            Completions a(pair,none,wheels[i]),b(pair,with,wheels[i]);
            auto const& spec=options[i];
            auto prefix=[&](std::ostream& output){
                output<<reference<<'\t'<<spec.code<<'\t'<<spec.error<<'\t';
            };
            prefix(std::cout);
            std::cout<<x<<'\t'<<y<<'\t'<<base[cell]<<'\t'<<context[cell]<<'\t'<<a.total<<'\t'<<b.total<<'\t'
                     <<a.best<<'\t'<<a.peak<<'\t'<<a.sumSquares<<'\t'<<b.best<<'\t'<<b.peak<<'\t'<<b.sumSquares<<'\n';
            if (x!="NOT" || y!="MAN") continue;
            for (unsigned r=0;r<26;++r) {
                double ratio=0;
                for (unsigned t=0;t<26;++t) {
                    double v=a.weight[r][t],w=b.weight[r][t];
                    if ((v==0)!=(w==0)) throw std::logic_error("Inconsistent support");
                    if (v>0) {
                        if (!ratio) ratio=w/v;
                        if (std::abs(w/(v*ratio)-1)>1.e-10) throw std::logic_error("Cue depends on the hook");
                    }
                    prefix(std::cerr);
                    std::cerr<<char('A'+r)<<'\t'<<char('A'+t)<<'\t'<<v<<'\t'<<w<<'\n';
                }
            }
        }
    }
}
