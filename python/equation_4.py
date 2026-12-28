"""Exact check of equation (4): for tasks in different parts of a parallel composition, the reversed order is
equally likely within one run and across two runs. All partial orders with up to 5 tasks.

Usage: python3 equation_4.py
"""

from fractions import Fraction as F
from itertools import permutations
from math import comb


def h(m, r, s):
    return F(sum(comb(k + s - 1, k) * comb(2 * m - k - s, m - s) for k in range(r)), comb(2 * m, m))


def orders(n):
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for m in range(1 << len(E)):
        R = {E[i] for i in range(len(E)) if m >> i & 1}
        if all((a, d) in R for a, b in R for c, d in R if b == c):
            yield R


for n in (2, 3, 4, 5):
    H = [[h(n, r, s) for s in range(1, n + 1)] for r in range(1, n + 1)]
    same = other = bad = 0
    low = None
    for R in orders(n):
        comp = list(range(n))
        for _ in range(n):
            for a, b in R:
                comp[a] = comp[b] = min(comp[a], comp[b])
        if len(set(comp)) == 1:
            continue
        ext = [q for q in permutations(range(n)) if all(q.index(a) < q.index(b) for a, b in R)]
        e = len(ext)
        pos = [[0] * n for _ in range(n)]
        for q in ext:
            for i, x in enumerate(q):
                pos[x][i] += 1
        for x in range(n):
            for y in range(n):
                if x != y and comp[x] != comp[y]:
                    q = sum(F(pos[x][i] * pos[y][j], e * e) * H[i][j] for i in range(n) for j in range(n))
                    inside = F(sum(w.index(y) < w.index(x) for w in ext), e)
                    same += 1
                    bad += q != inside
    print(f"n={n}: pairs in different parallel parts {same}, violations {bad}")
