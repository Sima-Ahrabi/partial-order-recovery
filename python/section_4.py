"""Exact checks for Theorems 4.1 and 4.2, the coordinated runs and Proposition 4.4, on small orders.

Usage: python3 section_4.py
"""

import random
from fractions import Fraction as F
from itertools import permutations
from math import exp, log, log1p, ceil


def orders(n):
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for m in range(1 << len(E)):
        R = {E[i] for i in range(len(E)) if m >> i & 1}
        if all((a, d) in R for a, b in R for c, d in R if b == c):
            yield R


def prio(n, need, r):
    o = ()
    while len(o) < n:
        o += (max((x for x in range(n) if x not in o and need[x] <= set(o)), key=lambda x: r[x]),)
    return o


def inter(n, S):
    return {(x, y) for x in range(n) for y in range(n) if x != y and all(s.index(x) < s.index(y) for s in S)}


print("Theorem 4.1 and 4.2")
for n in (2, 3, 4, 5):
    bad = [0] * 4
    k = 0
    worst = 0.0
    for R in orders(n):
        k += 1
        need = [{a for a, b in R if b == j} for j in range(n)]
        S = {}

        def go(o, w):
            if len(o) == n:
                S[o] = w
                return
            a = [x for x in range(n) if x not in o and need[x] <= set(o)]
            for x in a:
                go(o + (x,), w / len(a))

        go((), F(1))
        u = 0.0
        for x in range(n):
            j = len(need[x]) + 1
            for y in range(n):
                if x != y and (x, y) not in R and (y, x) not in R:
                    p = sum(w for s, w in S.items() if s.index(x) < s.index(y))
                    bad[0] += p < F(1, 2**j)
                    u += float((1 - p)) ** (2 ** (n + 1))
        for c in range(1, n + 1):
            bad[1] += sum(len(need[x]) + 1 == n - c for x in range(n)) > c + 1
        worst = max(worst, u)
        for r in permutations(range(n)):
            x = r.index(0)
            s = prio(n, need, r)
            bad[2] += any(
                s.index(y) > s.index(x) for y in range(n) if y != x and (x, y) not in R and (y, x) not in R
            )
        g = random.Random(
            k
        )  # n coordinated runs: in run x, task x waits as long as possible; other choices at random
        S2 = []
        for x in range(n):
            o = ()
            while len(o) < n:
                a = [z for z in range(n) if z not in o and need[z] <= set(o)]
                b = [z for z in a if z != x] or a
                o += (g.choice(b),)
            S2.append(o)
        bad[3] += inter(n, S2) != R
    print(
        f"  n={n}, {k} orders: Pr[x before y]<2^-j: {bad[0]}; more than k+1 tasks with n-k: {bad[1]}; lowest priority not after all incomparable tasks: {bad[2]}; n coordinated runs wrong: {bad[3]}; largest error bound at 2^(n+1) runs {worst:.4f}"
    )
z = exp(-4)
print("  sum k(k+1)e^(-4k) =", round(2 * z / (1 - z) ** 3, 4))
print(
    "Proposition 4.4: runs under Q and P_i are equal, with all sets of available tasks, unless z_i is the last z under Q"
)


def allruns(n, need):  # every possible run as list of (available set, choice)
    out = []

    def go(o, rec):
        if len(o) == n:
            out.append((o, tuple(rec)))
            return
        a = tuple(x for x in range(n) if x not in o and need[x] <= set(o))
        for x in a:
            go(o + (x,), rec + [(a, x)])

    go((), [])
    return out


for n in (3, 4, 5, 6):
    y = n - 1
    Q = [set() for _ in range(n)]
    Q[y] = set(range(y))
    RQ = allruns(n, Q)
    bad = 0
    c = 0
    for i in range(y):
        P = [set() for _ in range(n)]
        P[y] = set(range(y)) - {i}
        RP = {o: rec for o, rec in allruns(n, P)}
        for o, rec in RQ:
            last = [z for z in o if z != y][-1]
            c += 1
            if last != i:
                bad += RP.get(o) != rec
    print(f"  n={n}: comparisons {c}, violations {bad}")
print(
    "Numbers: step-by-step, necessary at 5%:",
    {n: ceil(log(10) / -log1p(-(2.0 ** -(n - 1)))) for n in (10, 20, 30)},
    "| random priorities, enough:",
    {n: ceil(n * log(n / 0.05)) for n in (10, 20, 30)},
    "| every scheduler, necessary:",
    {n: ceil(F(19 * n, 20)) - 1 for n in (10, 20, 30)},
)
