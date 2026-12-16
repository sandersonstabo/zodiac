#include "../../src/emission/runs.hpp"
#include <cassert>

using namespace emission;
using namespace emission::runs;

int main() {
    std::mt19937_64 rng(546971);
    for (unsigned alphabet:{1,2,3,7,26}) for (unsigned sample=0;sample<128;++sample) {
        std::array<unsigned,13> x;
        std::array<unsigned,32> y;
        for (auto& a:x) a=rng()%alphabet;
        for (auto& a:y) a=rng()%alphabet;
        if (sample%3==0) std::copy(x.begin(),x.end(),y.begin()+sample%20);
        Alignments matches;
        matches.add(x,y,.375);
        matches.add(x,y,.625);
        matches.accumulate();
        unsigned best=0;
        for (unsigned i=0;i<13;++i) for (unsigned j=0;j<32;++j) {
            unsigned width=0;
            while (i+width<13 && j+width<32 && x[i+width]==y[j+width]) ++width;
            best=std::max(best,width);
            for (unsigned n=2;n<=13;++n) assert(matches.runs[index(i,j,n)]==double(width>=n));
        }
        for (unsigned n=0;n<=13;++n) assert(matches.longest[n]==double(n==best));
    }
    auto target=examples("target",1).front();
    auto capacity=inventory("z408");
    Wheels wheels(.25);
    for (auto variant:variants) {
        auto data=reading(target,variant);
        Labels labels(data);
        Summary summary(2);
        for (unsigned b=0;b<2;++b) {
            auto& out=summary.blocks[b];
            out.joint=b+1;
            for (unsigned m=0;m<64;++m) {
                State s(wheels,capacity,26);
                for (unsigned j=0;j<data.labels.size();++j) s.key[j]=(j%26)*width;
                auto set=[&](char c,char a){s.key.at(data.labels.find(c))=(a-'A')*width;};
                std::string_view txt="OFTHEIBR";
                for (unsigned i=0;i<8;++i) set(std::string_view("AENz0KM[")[i],txt[i]);
                for (char c:std::string_view("kLCPW")) set(c,'U');
                for (unsigned i=0;i<6;++i) if (m>>i&1)
                    s.key.at(data.labels.find(links[i][1]))=s.key.at(data.labels.find(links[i][0]));
                out.record(labels,s,b?1./64:double(m==0));
            }
        }
        summary.finish();
        auto probability=[&](unsigned i) {
            return summary.measure([&](Block const& b){return b.include[i];}).mean;
        };
        assert(probability(33)==0);
        assert(probability(14)==1./12);
        assert(probability(1)==1./6);
        assert(probability(3)==1./12);
        for (auto& b:summary.blocks) {
            assert(b.phrase[0]==0 && b.phrase[2]==0);
            auto p=b.align.runs[index(9,6,4)];
            if (variant=="printed") assert(p==0);
            if (variant=="short132" || variant=="adjacent") assert(p==b.include[1]);
            if (variant=="short312") assert(p==b.include[32]);
            if (variant=="short132" && p) assert(decode(b.words.begin()->first)=="TROB");
        }
    }
}
