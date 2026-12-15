#include "reuse.hpp"

#include <charconv>
#include <iostream>

using namespace reuse;

namespace {
void scores(std::string_view code, std::string_view kind, int sample, Results const& data, int x, int y) {
    for (size_t i = 0; i < data.size(); ++i) {
        auto const& row = data[i];
        std::cout << code << '\t' << kind << '\t' << sample << '\t' << families[i] << '\t' << row.x.score
                  << '\t' << row.y.score << '\t' << row.both.score << '\t' << x << '\t' << y << '\n';
    }
}

void report(std::string_view code, Messages const& raw, Results const& actual, Search const& search,
            language::Logs const& model) {
    for (size_t i = 0; i < actual.size(); ++i) {
        auto const& row = actual[i];
        auto text = [&](Winner const& selected, bool left) {
            auto const& side = left ? search.xs : search.ys;
            auto j = left ? selected.i : selected.j;
            auto message = in_order(left ? raw.x : raw.y, side.paths[j]);
            return complete(message, selected.hook, model);
        };
        auto x = text(row.both, true), y = text(row.both, false);
        auto a = text(row.x, true), b = text(row.y, false);
        if (model.score(x) + model.score(y) != row.both.score || model.score(a) != row.x.score ||
            model.score(b) != row.y.score) throw std::logic_error("Failed to reconstruct winner");
        std::cerr << code << '\t' << families[i] << '\t' << search.xs.labels[row.both.i] << '\t'
                  << search.ys.labels[row.both.j] << '\t' << static_cast<char>('A' + row.both.hook)
                  << '\t' << x << '\t' << y << '\t' << a << '\t' << b << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 1;
    int samples = 999;
    if (argc == 3) {
        std::string_view raw(argv[2]);
        auto result = std::from_chars(raw.data(), raw.data() + raw.size(), samples);
        if (result.ec != std::errc{} || result.ptr != raw.data() + raw.size() || samples < 0) return 1;
    }
    language::Sources docs(argv[1]);
    language::Logs model(language::Model(docs.train), language::Model(docs.letters));
    Search search;
    Messages messages = Messages::printed();
    std::cout << "key\tset\tsample\troute\tx\ty\tboth\tknown_x\tknown_y\n";
    std::cerr << "key\troute\tx_order\ty_order\thook\tx\ty\tfree_x\tfree_y\n";
    for (std::string name : {"z340", "z408"}) {
        auto old = messages.known(Solution(name));
        auto fixed = messages.apply(old);
        auto actual = search.run(fixed, model);
        scores(name, "key", 0, actual, 0, 0);
        report(name, fixed, actual, search, model);
        for (bool narrow : {false, true}) {
            std::vector<Results> output(samples);
            #pragma omp parallel for schedule(dynamic, 1)
            for (int i = 0; i < samples; ++i) {
                std::mt19937_64 rng(6290170ULL + i + narrow * 9000001);
                auto guess = messages.apply(permute(messages, old, narrow, rng));
                output[i] = search.run(guess, model);
            }
            for (int i = 0; i < samples; ++i)
                scores(name, narrow ? "restricted" : "shuffled", i + 1, output[i], 0, 0);
            std::cout.flush();
        }
        for (std::string source : {"z340", "z408"}) {
            auto pairs = planted::trials_for(read_solution(source));
            std::vector<Results> output(pairs.size());
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t i = 0; i < pairs.size(); ++i) {
                auto const& trial = pairs[i];
                Messages signs{trial.short_part.cipher, trial.long_part.cipher};
                auto known = signs.recover({trial.short_part.literal, trial.long_part.literal});
                for (size_t j = 0; j < known.size(); ++j)
                    if (!old[j]) known[j] = 0;
                output[i] = search.run(signs.apply(known), model);
            }
            for (size_t i = 0; i < pairs.size(); ++i) {
                int x = model.score(pairs[i].short_part.literal), y = model.score(pairs[i].long_part.literal);
                if (x + y > output[i][0].both.score) throw std::logic_error("Literal reading was lost");
                scores(name, source, i + 1, output[i], x, y);
            }
        }
    }
}
