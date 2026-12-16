#pragma once

#include "segments.hpp"
#include "../spacing/lexicon.hpp"
#include <fstream>

namespace surroundings {
struct Weight {
    double book{},writer{},typoBook{},typoWriter{};

    static Weight unit() {return {1.,1.,0.,0.};}

    void add(Weight a) {
        book+=a.book;
        writer+=a.writer;
        typoBook+=a.typoBook;
        typoWriter+=a.typoWriter;
    }

    Weight operator*(Weight b) const {
        return {book*b.book,writer*b.writer,typoBook*b.book+book*b.typoBook,
                typoWriter*b.writer+writer*b.typoWriter};
    }

    Weight normalized(Weight scale) const {
        if (!scale.book || !scale.writer) throw std::logic_error("Empty length model");
        return {book/scale.book,writer/scale.writer,typoBook/scale.book,typoWriter/scale.writer};
    }
};

struct Sources {
    static constexpr uint64_t writerUnit=uint64_t{1}<<40;
    std::array<std::vector<std::pair<std::string,uint64_t>>,20> words;
    std::array<Weight,20> norm{};
    uint64_t books{},writer{};

    Sources(spacing::Frequencies general,spacing::Frequencies local) {
        for (auto& [word,count]:local) general[word]+=writerUnit*count;
        for (auto const& [word,n]:general) {
            auto k=word.size();
            if (word=="INCHES" || word=="RADIANS" || word=="IAMNOTONLYMAN" || word=="IAMNOTONOYMIN") continue;
            books+=n%writerUnit;
            writer+=n/writerUnit;
            if (k>0 && k<=19) words[k].emplace_back(word,n);
        }
        if (!books || !writer || books>writerUnit/512 || writer>(uint64_t{1}<<24)/512)
            throw std::invalid_argument("Invalid token totals");
        std::array<Weight,20> massByLength{};
        norm[0]=Weight::unit();
        for (unsigned k=1;k<=19;++k) {
            std::sort(words[k].begin(),words[k].end());
            uint64_t count=0;
            for (auto const& [_,n]:words[k]) count+=n;
            massByLength[k]=mass(count,0);
            for (unsigned i=1;i<=k;++i) norm[k].add(massByLength[i]*norm[k-i]);
        }
    }

    Weight mass(uint64_t exact,uint64_t altered) const {
        double book=double(exact%writerUnit)/books;
        double author=double(exact/writerUnit)/writer;
        double tyBook=double(altered%writerUnit)/books;
        double tyAuthor=double(altered/writerUnit)/writer;
        return {book,.75*book+.25*author,tyBook,.75*tyBook+.25*tyAuthor};
    }
};

inline Sources training(std::filesystem::path const& folder,std::filesystem::path const& writer) {
    spacing::Frequencies author;
    std::ifstream stream(writer);
    for (std::string word;stream>>word;) ++author[word];
    if (!stream.eof()) throw std::invalid_argument("Bad writer sample");
    return Sources(spacing::training(folder),author);
}
}
