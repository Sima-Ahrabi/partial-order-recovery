"""Algorithm 3.2 in a short and readable form, with exact fractions, and the example of Figure 2.

Usage: python3 algorithm_example.py
"""

import random
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import comb


@lru_cache(None)
def h(m, r, s):  # probability that the r-th of m sorted uniform numbers is larger than the s-th of m others
    return F(sum(comb(k + s - 1, k) * comb(2 * m - k - s, m - s) for k in range(r)), comb(2 * m, m))


def qhat(S, x, y):  # S: sequences restricted to the current set B
    N = len(S)
    m = len(S[0])
    X = [s.index(x) + 1 for s in S]
    Y = [s.index(y) + 1 for s in S]
    return sum(h(m, X[i], Y[j]) for i in range(N) for j in range(N) if i != j) / (N * (N - 1))


def restrict(S, B):
    return [tuple(x for x in s if x in B) for s in S]


def cuts(S):
    return [k for k in range(1, len(S[0])) if len({frozenset(s[:k]) for s in S}) == 1]


def groups(B, edges):
    p = {x: x for x in B}

    def f(x):
        while p[x] != x:
            x = p[x]
        return x

    for x, y in edges:
        p[f(x)] = f(y)
    g = {}
    for x in B:
        g.setdefault(f(x), set()).add(x)
    return list(g.values())


def recover(S, trace=None):  # returns the set of dependencies
    B = S[0]
    if len(B) == 1:
        return set()
    c = cuts(S)
    if c:  # step 2: series cuts
        ends = [0] + c + [len(B)]
        parts = [set(B[a:b]) for a, b in zip(ends, ends[1:])]
        D = {(x, y) for i, p in enumerate(parts) for q in parts[i + 1 :] for x in p for y in q}
    else:  # step 3: parallel groups
        Q = {
            (x, y): qhat(S, x, y) for x in B for y in B if x != y and all(s.index(x) < s.index(y) for s in S)
        }
        parts = None
        for t in sorted(set(Q.values())) + [F(2)]:  # from the largest groups to single tasks
            G = groups(B, [e for e in Q if Q[e] >= t])
            if len(G) > 1 and all(len(g) == 1 or cuts(restrict(S, g)) for g in G):
                parts = G
                break
        D = set()
        if trace is not None:
            trace.append((Q, t, parts))
    for p in parts:
        D |= recover(restrict(S, p), trace)
    return D


def intersection(S):
    return {(x, y) for x in S[0] for y in S[0] if x != y and all(s.index(x) < s.index(y) for s in S)}


if __name__ == "__main__":
    # check of h by complete enumeration
    for m in (1, 2, 3):
        W = set(permutations([0] * m + [1] * m))
        for r in range(1, m + 1):
            for s in range(1, m + 1):
                v = sum(
                    [i for i, c in enumerate(w) if c == 0][r - 1]
                    > [i for i, c in enumerate(w) if c == 1][s - 1]
                    for w in W
                )
                assert F(v, len(W)) == h(m, r, s)
    print("formula for h: correct for m=1,2,3")
    A = [f"a{i}" for i in range(1, 6)]
    C = [f"b{i}" for i in range(1, 6)]
    true = {(X[i], X[j]) for X in (A, C) for i in range(5) for j in range(i + 1, 5)}

    def run(g):
        w = [0] * 5 + [1] * 5
        g.shuffle(w)
        it = [iter(A), iter(C)]
        return tuple(next(it[c]) for c in w)

    # exact q for two parallel chains of five tasks
    ex = lambda i, j: F(sum(comb(k + j - 1, k) * comb(10 - k - j, 5 - j) for k in range(i)), comb(10, 5))
    print(
        "exact q inside a chain, neighbours:",
        [str(ex(i, i + 1)) for i in range(1, 5)],
        [round(float(ex(i, i + 1)), 3) for i in range(1, 5)],
    )
    print(
        "exact q between the chains, a1 b5:",
        ex(1, 5),
        " a1 b4:",
        ex(1, 4),
        " a2 b5:",
        ex(2, 5),
        " a1 b3:",
        ex(1, 3),
        " a2 b4:",
        ex(2, 4),
    )
    g = random.Random(2)
    S = [run(g) for _ in range(15)]
    print("sample of 15 runs, seed 2:")
    for s in S:
        print("  ", " ".join(s))
    tr = []
    D = recover(S, tr)
    I = intersection(S)
    Q, t, parts = tr[0]
    print(
        "algorithm correct:",
        D == true,
        "| intersection correct:",
        I == true,
        "| false dependencies in the intersection order:",
        len(I - true),
    )
    print(
        "neighbours in a chain:",
        {f"{x}{y}": round(float(Q[x, y]), 3) for X in (A, C) for x, y in zip(X, X[1:])},
    )
    print(
        "false pairs:",
        {f"{x}{y}": round(float(Q[x, y]), 4) for x, y in sorted(I - true, key=lambda e: -Q[e])},
    )
    print("smallest accepted t:", round(float(t), 3), "groups:", [sorted(p) for p in parts])
    ok = ok2 = 0
    R = 300
    g = random.Random(20)
    for _ in range(R):
        S = [run(g) for _ in range(15)]
        ok += recover(S) == true
        ok2 += intersection(S) == true
    print(f"{R} further samples with 15 runs: algorithm correct {ok}, intersection order correct {ok2}")
