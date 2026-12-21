import unittest
from itertools import product
from pathlib import Path
from string import ascii_uppercase
from unittest.mock import patch

from alternatives import models
from complete import Frame
from connected import unpack
from grammar import Span, Term, starts
from variants import across, connector_edits, surviving, term_edits


def independent_edits(w):
    for i in range(len(w) + 1):
        for c in ascii_uppercase:
            yield w[:i] + c + w[i:]
            if i < len(w) and c != w[i]:
                yield w[:i] + c + w[i + 1 :]
        if i < len(w):
            yield w[:i] + w[i + 1 :]
        if i + 1 < len(w) and w[i] != w[i + 1]:
            yield w[:i] + w[i : i + 2][::-1] + w[i + 2 :]


def all_places(frame, target):
    for w in set(independent_edits(target)):
        for i in range(33 - len(w)):
            known = frame.pin(enumerate(w, i))
            if known and next(frame.branches(known), None):
                yield (i, w), frame.summary(known)[0]


def separate(frame, terms, link, reverse):
    def limited(index):
        return terms[index : index + 1]

    with (
        patch("grammar.expressions", limited),
        patch("variants.expressions", limited),
        patch("variants.joins", (link,)),
    ):
        for gen in (term_edits, connector_edits, across):
            for v in gen(frame):
                if v.relation != link or (v.angle.start > v.distance.start) != reverse:
                    continue
                t = surviving(frame, v)
                if t:
                    sites = sorted(v.positions())
                    i = sites[0][0]
                    w = "".join(c for _, c in sites)
                    if [j for j, _ in sites] != list(range(i, i + len(w))):
                        raise ValueError("Bad segmentation")
                    yield (i, w), t[0]


class Grammar(unittest.TestCase):
    def test_separate_edits_match_direct_joined_edits(self):
        for angle, link, distance, reverse in (
            ("TWO RADIANS", "AND", "AN INCH", False),
            ("A RADIAN", "PLUS", "ONE INCH", False),
            ("A RADIAN", "AND", "ONE INCH", True),
        ):
            with self.subTest(angle=angle, link=link, distance=distance, reverse=reverse):
                f = Frame.load(Path("data"), 0, 5)
                terms = (Term("a", angle), Term("d", distance))
                left, right = terms[::-1] if reverse else terms
                expected = dict(all_places(f, left.text + link + right.text))
                self.assertTrue(expected)
                self.assertEqual(dict(separate(f, terms, link, reverse)), expected)

    def test_filters_preserve_completions(self):
        for pad, width in product((0, 1), (5, 6)):
            for method, frame in models(Path("data"), pad, width).items():
                for index, phrases in enumerate(
                    (
                        ("A RADIAN", "FIVE RADIANS", "ONE QUARTER RADIAN"),
                        ("ONE INCH", "SIX INCHES", "HALF AN INCH"),
                    )
                ):
                    with self.subTest(pad=pad, width=width, method=method, side=index):
                        terms = tuple(Term("test", s) for s in phrases)
                        expected = set()
                        for term in terms:
                            for i in range(33 - len(term.text)):
                                fixed = frame.pin(enumerate(term.text, i))
                                if fixed and next(frame.branches(fixed), None):
                                    expected.add(Span(i, term))
                        with patch("grammar.expressions", return_value=terms):
                            self.assertEqual(set(starts(frame, index)), expected)

    def test_edges_and_inverse_for_changed_lengths(self):
        frame = Frame.load(Path("data"), 0, 5)
        row = {
            "angle_start": "16",
            "position": "7",
            "angle": "ARADIAN",
            "angle_name": "A RADIAN",
            "distance_start": "27",
            "distance": "ONEINC",
            "distance_name": "ONE INCH",
            "required": "PLUS",
            "link": "PLUS",
            "readings": "1",
        }
        e = unpack("a", frame, row)
        y = "SCSSOGODSBOLLGHARADIANPLUSONEINC"
        scored = e.switch(y, e.actual, e.intended)
        self.assertEqual(scored, y + "H")
        self.assertEqual({j for j in range(35) if e.cuts >> j & 1}, {0, 15, 16, 22, 26, 29, 32})
        self.assertEqual(e.switch(scored, e.intended, e.actual), y)
        self.assertEqual({j for j in range(35) if e.edges() >> j & 1}, {0, 15, 16, 22, 26, 29, 33})
        with self.assertRaises(ValueError):
            e.switch(y, "ARADIANPLUSONEINH", e.intended)
        with self.assertRaises(ValueError):
            unpack("a", frame, row | {"distance_start": "28"})
