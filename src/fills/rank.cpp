#include "channel.hpp"
#include <iomanip>
#include <iostream>
#include <sstream>

namespace fills {
struct Trial {
    std::string source;
    size_t offset;
    std::string text;

    bool hidden() const {return source=="z13";}
};

std::vector<Trial> trials(std::istream& in) {
    std::vector<Trial> items;
    for (std::string row;std::getline(in,row);) {
        std::istringstream entry(row);
        Trial t;
        std::string extra;
        if (!(entry>>t.source>>t.offset>>t.text) || entry>>extra ||
            t.text.size()!=13 || !std::ranges::all_of(t.text,spacing::capital))
            throw std::invalid_argument("Expected source, offset and 13 letters");
        items.push_back(std::move(t));
    }
    if (items.empty() || !in.eof()) throw std::invalid_argument("Missing input");
    return items;
}

std::string expand(Trial const& t,unsigned k) {
    auto text=t.text;
    text[1]=static_cast<char>('A'+k/26);
    text[9]=static_cast<char>('A'+k%26);
    return text;
}

std::string fill(unsigned k) {
    return {static_cast<char>('A'+k/26),static_cast<char>('A'+k%26)};
}

using Distribution=std::array<double,676>;

void report(std::ostream& out,Trial const& t, std::string_view language, Boundary b,
            std::string_view model, Distribution const& probs) {
    auto best=std::max_element(probs.begin(),probs.end());
    double mass=0;
    for (double p:probs) mass+=p;
    if (!(mass>0) || !std::isfinite(mass)) throw std::invalid_argument("Invalid mass");
    auto write=[&](unsigned k) {
        unsigned lower=1,upper=0;
        for (double p:probs) {
            lower+=p>probs[k];
            upper+=p>=probs[k];
        }
        out<<t.source<<'\t'<<t.offset<<'\t'<<language<<'\t'<<(b==Phrase?"phrase":"fragment")
           <<'\t'<<model<<'\t'<<fill(k)<<'\t'<<lower<<'\t'<<upper<<'\t'<<probs[k]/mass
           <<'\t'<<fill(static_cast<unsigned>(best-probs.begin()))<<'\t'<<*best/mass
           <<'\t'<<mass<<'\n';
    };
    if (t.hidden()) {
        for (unsigned k=0;k<676;++k) write(k);
    } else write((t.text[1]-'A')*26+t.text[9]-'A');
}

std::string rank(Lexicon const& lex, Trial const& t, std::string_view language) {
    std::array<std::array<Distribution,3>,2> scores;
    for (unsigned k=0;k<676;++k) {
        Values v=lex.score(expand(t,k));
        for (Boundary b:{Fragment,Phrase}) {
            auto& s=scores[b];
            s[0][k]=v[Literal][b];
            s[1][k]=.7*v[Literal][b]+.3*v[Replace][b];
            s[2][k]=.7*v[Literal][b]+.21*v[Replace][b]+.03*(v[Add][b]+v[Omit][b]+v[Swap][b]);
        }
    }
    std::ostringstream out;
    out<<std::setprecision(15);
    for (Boundary b:{Fragment,Phrase}) {
        report(out,t,language,b,"literal",scores[b][0]);
        report(out,t,language,b,"change",scores[b][1]);
        report(out,t,language,b,"varied",scores[b][2]);
    }
    return out.str();
}

void run(Lexicon const& lex, std::vector<Trial> const& rows, std::string_view language) {
    std::vector<std::string> result(rows.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i=0;i<rows.size();++i) result[i]=rank(lex,rows[i],language);
    for (auto const& text:result) std::cout<<text;
    std::cout.flush();
}
}

int main(int argc,char** argv) {
    using namespace fills;
    if (argc!=3) throw std::invalid_argument("Expected input folder and writer token file");
    auto rows=trials(std::cin);
    std::ifstream in(argv[2]);
    spacing::Frequencies early;
    for (std::string w;in>>w;) ++early[w];
    if (!in.eof() || early.empty()) throw std::invalid_argument("Missing writer words");
    Lexicon model(13,spacing::training(argv[1]));
    std::cout<<"source\toffset\tlanguage\tboundary\tmodel\tfill\tlow\thigh\tprobability\tfirst\ttop\tmass\n";
    run(model,rows,"books");
    model.blend(early,.25);
    run(model,rows,"writer");
}
