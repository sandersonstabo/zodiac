import unittest
from itertools import combinations, product
from string import ascii_uppercase

from certificate import blockers, challenge, compact, greedy
from transfer import pool
from wheels import strict
from whole import repeated


class CompactSearch(unittest.TestCase):
    def test_compact_covers_and_only_adds_valid_fillings(self):
        pairs = ((0, 25), (1, 31), (5, 13))
        text = "ABCDEFGHIJKLMNOPQRSTUVWXYZABCDEF"
        w = "".join(text[next((i for i, j in pairs if t == j), t)] for t in range(len(text)))
        for site in range(len(w)):
            changed = w[:site] + "Z" + w[site + 1 :]
            omitted = w[:site] + w[site + 1 :]
            inserted = w[:site] + "Q" + w[site:]
            swapped = w[:site] + w[site : site + 2][::-1] + w[site + 2 :]
            for source in {changed, omitted, inserted, swapped}:
                direct = set(pool([source], pairs))
                represented = set(compact(pairs, [source]))
                expanded = {p.replace(" ", a) for p in represented for a in ascii_uppercase}
                self.assertEqual(expanded, direct)

    def test_unavoidable_pairs_survive_larger_alphabets(self):
        for raw in product("ABC", repeat=5):
            u = "".join(raw)
            paths = ["AACB", "ABCA"]
            for (i, j), pair in blockers(paths, u).items():
                self.assertEqual(u[i] + u[j], pair)
                for x in paths:
                    for d in range(2, 5):
                        for group in combinations("ABCD", d):
                            if set(pair) <= set(group):
                                self.assertFalse(strict(x, u, ["".join(group)]))

    def test_fork_eliminates_an_assignment_that_passes_pair_tests(self):
        u = "k[z"
        paths = ("z[",)
        self.assertTrue(all(strict(paths[0], u, [a + b]) for a, b in combinations(u, 2)))
        self.assertFalse(strict(paths[0], u, [u]))
        self.assertEqual(challenge(paths, u, ["BBB", "BBC"]), ("", [(u, "BBB", 1), (u, "BBC", 0)]))

    def test_cover_eliminates_conflicts_after_letter_selection(self):
        u = "ABACBC"
        paths = ("AACB", "CCBA")
        pairs = repeated(u)
        words = {"".join(dict(zip("ABC", t))[k] for k in u) for t in product("XYZ", repeat=3)}
        cover, pending = challenge(paths, u, words)
        kept = {w for _, w, _ in pending}
        for w in words:
            self.assertTrue(all(w[i] == w[j] for i, j in pairs))
            eliminated = any(w[u.index(a)] == w[u.index(b)] for a, b in zip(cover[::2], cover[1::2], strict=True))
            self.assertEqual(eliminated, w not in kept)
            if eliminated:
                for path in paths:
                    groups = ["".join(c for c in "ABC" if w[u.index(c)] == v) for v in set(w)]
                    self.assertFalse(strict(path, u, groups))
        with self.assertRaises(ValueError):
            greedy([frozenset()])
