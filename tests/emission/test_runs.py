import unittest
from collections import Counter

from runs import Sample, collapse, supersets, union_bound


def readings(phrase):
    x, y = "AENz0K0M0[NAM", "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9"
    key = dict(zip("AENz0CLP", "OFTHEOTE", strict=True)) if phrase else {}
    a = "".join(key.get(c, c) for c in x)
    b = "".join(key.get(c, c) for c in y)
    return a, b


def result(a, b):
    links = ((2, 6), (2, 27), (0, 0), (4, 29), (5, 30), (4, 6))
    mask = sum((a[x] == b[y]) << i for i, (x, y) in enumerate(links))
    data = {}

    def save(k, v, x, y, n):
        data[k, str(v), x, y] = Sample(n, 0, n, n, 1)

    save("log", "joint", 0, 0, -1)
    for k in range(64):
        save("exact", k, 0, 0, int(k == mask))
        save("include", k, 0, 0, int(k & mask == k))
    best = 0
    for n in range(2, 14):
        for x in range(14 - n):
            for y in range(33 - n):
                same = int(a[x : x + n] == b[y : y + n])
                save("run", n, x + 1, y + 1, same)
                best = max(best, same * n)
    for n in range(14):
        save("longest", n, 0, 0, int(best == n))
    for i in range(4):
        save("phrase", i, 1, 26, int((mask & 14) == 14 and i == 1))
    return data


class OverlapTests(unittest.TestCase):
    def test_masks(self):
        counts = Counter([1, 3, 5, 1, 6, 4, 5, 6, 3, 3])
        exact = [counts[i] for i in range(8)]
        targets = [sum(n for j, n in counts.items() if i & j == i) for i in range(8)]
        self.assertEqual(supersets(exact), targets)
        with self.assertRaises(ValueError):
            supersets(exact[:-1])

    def test_joint_check(self):
        for flag in (False, True):
            data = result(*readings(flag))
            collapse(data, "printed")
            data["run", "5", 1, 26] = Sample(1 - int(flag), 0, 1 - int(flag), 1 - int(flag), 1)
            with self.assertRaises(ArithmeticError):
                collapse(data, "printed")

    def test_missing_and_invalid_mass(self):
        data = result(*readings(True))
        del data["run", "5", 3, 12]
        with self.assertRaises(ValueError):
            collapse(data, "printed")
        empty = Sample(0, 0, 0, 0, 0)
        one = Sample(0.1, 0.02, 0.08, 0.12, 0.23)
        two = Sample(0.3, 0.04, 0.32, 0.28, 0.22)
        self.assertEqual(union_bound([one], empty), ("", ""))
        p, q = union_bound([one], two)
        self.assertAlmostEqual(p, 1 / 3)
        self.assertAlmostEqual(q, (0.02 + 0.04 / 3) / 0.3)
