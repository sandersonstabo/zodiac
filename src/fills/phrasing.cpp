#include "sequence.hpp"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <sstream>

namespace phrasing {
struct Trial {
    std::string document;
    size_t offset;
    Id prompt;
    std::string text;

    Block left() const {return {prompt,shortId(text.substr(3,3)),true};}
    Block right() const {return {shortId(text.substr(3,3)),shortId(text.substr(10,3)),false};}
};

std::vector<Trial> trials(Text const& vocab,std::istream& in) {
    std::vector<Trial> out;
    for (std::string line;std::getline(in,line);) {
        std::istringstream row(line);
        std::string cue,extra;
        Trial t;
        if (!(row>>t.document>>t.offset>>cue>>t.text) || row>>extra || t.text.size()!=13 ||
            !std::ranges::all_of(t.text,spacing::capital) ||
            (cue!="-" && !std::ranges::all_of(cue,spacing::capital)))
            throw std::invalid_argument("Invalid frame");
        t.prompt=vocab.find(cue);
        out.push_back(std::move(t));
    }
    if (!in.eof() || out.empty() || out.back().document!="z13") throw std::invalid_argument("Missing target");
    return out;
}

constexpr std::string_view names[3]={"separate","adjacent","prompted"};

std::string evaluate(Chain const& chain,Trial const& t,std::string_view corpus) {
    auto x=predict(chain,t.left(),t.text.substr(0,3),1);
    auto y=predict(chain,t.right(),t.text.substr(6,4),3);
    std::ostringstream out;
    out<<std::setprecision(15);
    bool target=t.document=="z13";
    for (unsigned k=0;k<3;++k) for (bool noisy:{false,true}) {
        std::array<double,676> scores{};
        for (unsigned i=0;i<676;++i) scores[i]=joint(x,y,i/26,i%26,k,noisy);
        double mass=std::accumulate(scores.begin(),scores.end(),0.);
        if (!(mass>0) || !std::isfinite(mass)) throw std::logic_error("Impossible observation");
        unsigned best=static_cast<unsigned>(std::max_element(scores.begin(),scores.end())-scores.begin());
        auto write=[&](unsigned index) {
            unsigned lo=1,hi=0;
            for (double p:scores) {
                lo+=p>scores[index];
                hi+=p>=scores[index];
            }
            out<<t.document<<'\t'<<t.offset<<'\t'<<corpus<<'\t'<<names[k]<<'\t'<<(noisy?"change":"literal")
               <<'\t'<<char('A'+index/26)<<char('A'+index%26)<<'\t'<<lo<<'\t'<<hi<<'\t'<<scores[index]/mass
               <<'\t'<<char('A'+best/26)<<char('A'+best%26)<<'\t'<<scores[best]/mass<<'\t'<<mass
               <<'\t'<<(chain.prob(t.prompt)>0)<<'\t'<<(chain.prob(t.left().after)>0)
               <<'\t'<<(chain.prob(t.right().after)>0)<<'\n';
        };
        if (target) {
            for (unsigned i=0;i<676;++i) write(i);
        } else write((t.text[1]-'A')*26+t.text[9]-'A');
    }
    return out.str();
}

std::string spell(size_t index,size_t n) {
    std::string word(n,'A');
    for (size_t i=n;i-->0;index/=26) word[i]=static_cast<char>('A'+index%26);
    return word;
}

size_t encode(std::string_view word) {
    size_t i=0;
    for (char c:word) i=26*i+static_cast<unsigned>(c-'A');
    return i;
}

size_t power(size_t n) {
    size_t v=1;
    while (n--) v*=26;
    return v;
}

std::string spaced(std::string const& text,unsigned cuts) {
    std::string words;
    for (size_t i=0;i<text.size();++i) {
        words+=text[i];
        if ((cuts>>i)&1) words+=' ';
    }
    return words;
}

void partitions(Chain const& chain,Block block,std::string word,unsigned gap,
                std::string_view corpus,std::ostream& out) {
    for (char c='A';c<='Z';++c) {
        word[gap]=c;
        for (bool altered:{false,true}) {
            std::array<std::vector<std::pair<double,std::string>>,3> paths;
            auto append=[&](std::string const& original) {
                enumerate(chain,block,original,[&](unsigned v,Mass m) {
                    for (unsigned k=0;k<3;++k) paths[k].emplace_back(m[k],spaced(original,v));
                });
            };
            if (altered) {
                auto text=word;
                for (size_t j=0;j<word.size();++j) {
                    for (char q='A';q<='Z';++q) if (q!=word[j]) {
                        text[j]=q;
                        append(text);
                    }
                    text[j]=word[j];
                }
            } else append(word);
            for (unsigned k=0;k<3;++k) {
                auto& scores=paths[k];
                double total=0;
                for (auto const& entry:scores) total+=entry.first;
                auto count=std::min<size_t>(8,scores.size());
                std::partial_sort(scores.begin(),scores.begin()+count,scores.end(),std::greater<>());
                for (size_t i=0;i<count;++i)
                    out<<corpus<<'\t'<<names[k]<<'\t'<<word<<'\t'<<altered<<'\t'<<scores[i].second
                       <<'\t'<<scores[i].first/total<<'\t'<<total<<'\n';
            }
        }
    }
}

void evidence(Chain const& chain,Block block,std::string pattern,unsigned gap,
              std::string_view corpus,std::ostream& out) {
    auto n=pattern.size(),size=power(n);
    std::vector<Mass> raw(size);
    #pragma omp parallel for schedule(static)
    for (size_t i=0;i<size;++i) raw[i]=sum(chain,block,spell(i,n));
    auto stride=power(n-gap-1);
    auto erase=[&](size_t i){return (i/(stride*26))*stride+i%stride;};
    size_t index=erase(encode(pattern));
    pattern[gap]='?';
    for (unsigned k=0;k<3;++k) {
        std::vector<long double> grouped(size/26);
        for (size_t i=0;i<size;++i) grouped[erase(i)]+=raw[i][k];
        for (bool noise:{false,true}) {
            auto weights=grouped;
            if (noise) for (size_t i=0;i<weights.size();++i) {
                long double different=25*grouped[i];
                for (size_t s=1;s<weights.size();s*=26) {
                    auto start=i-i/s%26*s;
                    for (size_t j=start;j<start+26*s;j+=s)
                        if (j!=i) different+=grouped[j];
                }
                weights[i]=(1.L-.3L*n/7)*grouped[i]+(.3L/175)*different;
            }
            long double total=0,tail=0;
            size_t rank=1;
            for (auto p:weights) {
                total+=p;
                if (p>weights[index]) ++rank;
                else tail+=p;
            }
            out<<corpus<<'\t'<<names[k]<<'\t'<<(noise?"change":"literal")<<'\t'<<pattern
               <<'\t'<<weights.size()<<'\t'<<rank<<'\t'<<weights[index]/total<<'\t'<<tail/total<<'\n';
        }
    }
}

void run(Text const& data,std::vector<Trial> const& rows,double mix,std::ofstream& rank,
         std::ofstream& quality,std::ofstream& parts) {
    Chain chain(data,mix);
    std::string corpus=mix ? "writer" : "books";
    std::vector<std::string> lines(rows.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i=0;i<rows.size();++i) lines[i]=evaluate(chain,rows[i],corpus);
    for (auto const& line:lines) rank<<line;
    auto const& t=rows.back();
    evidence(chain,t.left(),t.text.substr(0,3),1,corpus,quality);
    evidence(chain,t.right(),t.text.substr(6,4),3,corpus,quality);
    partitions(chain,t.left(),t.text.substr(0,3),1,corpus,parts);
    partitions(chain,t.right(),t.text.substr(6,4),3,corpus,parts);
}
}

int main(int argc,char** argv) {
    using namespace phrasing;
    if (argc!=3) throw std::invalid_argument("Expected inputs and output folder");
    std::filesystem::path folder(argv[2]);
    Text data;
    data.read(std::filesystem::path(argv[1])/"general-words.txt",false);
    data.read(folder/"sources.txt",true);
    for (char c='A';c<='Z';++c) data.append(std::string(1,c),false);
    std::ifstream in(folder/"frames.tsv");
    auto rows=trials(data,in);
    std::ofstream rank(folder/"sequence.tsv"),quality(folder/"blocks.tsv"),parts(folder/"parts.tsv");
    rank<<"source\toffset\tlanguage\tboundary\tmodel\tfill\tlow\thigh\tprobability\tfirst\ttop\tmass\tcue\tfirst_known\tlast_known\n";
    quality<<std::setprecision(15)<<"language\tcontext\tmodel\tpattern\toptions\trank\tprobability\ttail\n";
    parts<<std::setprecision(15)<<"language\tcontext\tblock\tchanged\treading\tshare\ttotal\n";
    for (double mix:{0.,.25}) run(data,rows,mix,rank,quality,parts);
    rank.close();quality.close();parts.close();
    if (!rank || !quality || !parts) throw std::runtime_error("Could not write results");
}
