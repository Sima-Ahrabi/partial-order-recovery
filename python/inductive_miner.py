"""Section S7: two parallel chains a1<...<ak and b1<...<bk, uniform sequences.

A separate implementation of the sequence and parallel cuts of the Inductive Miner of 2013, against the intersection
order. First the function imbase is compared with the condition of the claim in Section S7. Then this condition is
tested on many samples.
Usage: python3 inductive_miner.py     (needs numpy)
"""

import random, sys
import numpy as np
from itertools import combinations
from math import comb
from algorithm_example import intersection


def seqs(k):
    for pos in combinations(range(2 * k), k):
        s = []
        i = j = 0
        for p in range(2 * k):
            if p in pos:
                i += 1
                s.append(("a", i))
            else:
                j += 1
                s.append(("b", j))
        yield tuple(s)


def reach(V, E):
    R = {v: set() for v in V}
    for v in V:
        st = [v]
        while st:
            x = st.pop()
            for p, q in E:
                if p == x and q not in R[v]:
                    R[v].add(q)
                    st.append(q)
    return R


def comps(V, adj):
    left = sorted(V)
    out = []
    while left:
        c = [left.pop()]
        k = 0
        while k < len(c):
            x = c[k]
            k += 1
            for y in list(left):
                if adj(x, y):
                    left.remove(y)
                    c.append(y)
        out.append(set(c))
    return out


def imbase(
    L,
):  # set of dependencies, or None if there is no sequence cut and no parallel cut. Every task occurs exactly once in each run, so choice, loop and the model that allows everything are wrong here.
    L = set(L)
    V = set(next(iter(L)))
    if len(V) == 1:
        return set()
    E = {(s[i], s[i + 1]) for s in L for i in range(len(s) - 1)}
    St = {s[0] for s in L}
    En = {s[-1] for s in L}
    R = reach(V, E)
    C = comps(V, lambda x, y: (y in R[x]) == (x in R[y]))  # sequence cut
    if len(C) > 1:
        C = sorted(C, key=lambda c: -sum(1 for d in C if d is not c and next(iter(d)) in R[next(iter(c))]))
        D = {(x, y) for i, c in enumerate(C) for d in C[i + 1 :] for x in c for y in d}
    else:  # parallel cut (Definition 7): edges in both directions between all tasks of different parts, and a start and an end task in every part
        C = comps(V, lambda x, y: not ((x, y) in E and (y, x) in E))
        if len(C) < 2 or any(not (c & St) or not (c & En) for c in C):
            return None
        D = set()
    for c in C:
        r = imbase([tuple(x for x in s if x in c) for s in L])
        if r is None:
            return None
        D |= r
    return D


def masks(k):
    ix = {
        p: i
        for i, p in enumerate(
            [(x, y) for x in [("a", i) for i in range(1, k + 1)] for y in [("b", j) for j in range(1, k + 1)]]
            + [
                (y, x)
                for x in [("a", i) for i in range(1, k + 1)]
                for y in [("b", j) for j in range(1, k + 1)]
            ]
        )
    }
    A = list(seqs(k))
    M = np.zeros(len(A), dtype=np.uint64)
    X = np.zeros(len(A), dtype=np.uint8)
    for n, s in enumerate(A):
        for i in range(2 * k - 1):
            if (s[i], s[i + 1]) in ix:
                M[n] |= np.uint64(1) << np.uint64(ix[s[i], s[i + 1]])
        X[n] = 1 if all(c == "a" for c, _ in s[:k]) else 2 if all(c == "b" for c, _ in s[:k]) else 0
    return A, M, X, np.uint64((1 << (2 * k * k)) - 1)


if __name__ == "__main__":
    for k in (2, 3, 4, 5):
        A, M, X, full = masks(k)
        T = {((c, i), (c, j)) for c in "ab" for i in range(1, k + 1) for j in range(i + 1, k + 1)}
        one = [s for s, x in zip(A, X) if x == 1]
        print(
            f'k={k}: {len(A)} = C({2*k},{k}) sequences; a{k} directly before b1 in {sum(1 for s in A if any((s[i],s[i+1])==(("a",k),("b",1)) for i in range(2*k-1)))}; IMbase correct with all sequences: {imbase(A)==T}, with all sequences except this one: {imbase([s for s in A if s not in one])==T}'
        )
    g = random.Random(3)
    A, M, X, full = masks(5)
    k = 5
    T = {((c, i), (c, j)) for c in "ab" for i in range(1, 6) for j in range(i + 1, 6)}
    bad = 0
    ok = 0
    for r in range(400):
        n = [g.randrange(252) for _ in range(g.choice((200, 500, 925)))]
        a = imbase([A[i] for i in n]) == T
        b = np.bitwise_or.reduce(M[n]) == full
        bad += a != b
        ok += a
    print(f"rule against IMbase: 400 samples, IMbase correct in {ok}, different answers {bad}")
    G = np.random.default_rng(28)
    for N in (15, 100, 500, 924, 925, 1200, 1300, 1400):
        im = it = 0
        R = 100000
        for _ in range(100):
            n = G.integers(252, size=(R // 100, N))
            im += (np.bitwise_or.reduce(M[n], axis=1) == full).sum()
            it += (np.bitwise_or.reduce(X[n], axis=1) == 3).sum()
        print(
            f"chains of 5 tasks, N={N}, {R} samples: Inductive Miner correct {im/R:.4f}, intersection correct {it/R:.4f}, formula of Section S2 {1-2*(251/252)**N+(250/252)**N:.4f}",
            flush=True,
        )
