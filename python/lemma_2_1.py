"""Exact check of Lemma 2.1: if Q contains P, every valid sequence of Q is at least as likely under Q as under P.

All pairs of partial orders with up to 5 tasks, three rules. Then one task beside a chain.
Usage: python3 lemma_2_1.py
"""

import collections
from fractions import Fraction as F
from itertools import permutations


def orders(n):  # all partial orders for which 0,1,...,n-1 is a valid sequence (enough, up to names)
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for m in range(1 << len(E)):
        R = frozenset(E[i] for i in range(len(E)) if m >> i & 1)
        if all((a, d) in R for a, b in R for c, d in R if b == c):
            yield R


def laws(n, R):
    need = [{a for a, b in R if b == j} for j in range(n)]
    ext = [q for q in permutations(range(n)) if all(q.index(a) < q.index(b) for a, b in R)]
    U = {q: F(1, len(ext)) for q in ext}
    S = {}
    Q = collections.Counter()

    def go(o, w):
        if len(o) == n:
            S[o] = w
            return
        a = [x for x in range(n) if x not in o and need[x] <= set(o)]
        for x in a:
            go(o + (x,), w / len(a))

    go((), F(1))
    k = 0
    for r in permutations(range(n)):
        o = ()
        k += 1
        while len(o) < n:
            o += (max((x for x in range(n) if x not in o and need[x] <= set(o)), key=lambda x: r[x]),)
        Q[o] += 1
    return U, S, {q: F(c, k) for q, c in Q.items()}


for n in (2, 3, 4, 5):
    L = {R: laws(n, R) for R in orders(n)}
    pairs = bad = 0
    for P in L:
        for Q in L:
            if P < Q:
                pairs += 1
                for rule in range(3):
                    bad += any(L[Q][rule][s] < L[P][rule].get(s, 0) for s in L[Q][rule])
    print(f"n={n}: orders {len(L)}, pairs P inside Q {pairs}, violations {bad}")
print(
    'One task x beside a chain of k tasks. Without / with the extra dependency "x before the last chain task":'
)
for k in (2, 3, 4, 5):
    n = k + 1
    P = frozenset((i, j) for i in range(k) for j in range(i + 1, k))
    Q = P | {(k, k - 1)}
    A, B = laws(n, P), laws(n, Q)
    last = tuple(range(k)) + (k,)
    for r, name in enumerate(("uniform", "step-by-step", "random-priority")):
        ratio = sorted({B[r][s] / A[r][s] for s in B[r]})
        print(
            f"  k={k} {name:15s} x last: {A[r][last]} / {B[r].get(last,0)};  other sequences, probability with divided by without: from {ratio[0]} to {ratio[-1]}"
        )
