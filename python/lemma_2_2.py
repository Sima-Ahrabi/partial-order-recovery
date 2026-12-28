"""Exact checks for Section 2: Lemma 2.2, the numbers 48, 61 and 2,414,435, and the intersection order.

Usage: python3 lemma_2_2.py
"""

import collections
from fractions import Fraction as F
from itertools import permutations, product
from math import log, ceil


def orders(n):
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
    k = 0

    def go(o, w):
        if len(o) == n:
            S[o] = w
            return
        a = [x for x in range(n) if x not in o and need[x] <= set(o)]
        for x in a:
            go(o + (x,), w / len(a))

    go((), F(1))
    for r in permutations(range(n)):
        o = ()
        k += 1
        while len(o) < n:
            o += (max((x for x in range(n) if x not in o and need[x] <= set(o)), key=lambda x: r[x]),)
        Q[o] += 1
    return U, S, {q: F(c, k) for q, c in Q.items()}


print("1. Smallest possible sum of the two errors, compared with (1-d)^N (exact)")
for n, Ns in ((3, (1, 2, 3, 4)), (4, (1, 2))):
    L = {R: laws(n, R) for R in orders(n)}
    cases = equal = 0
    for P in L:
        for Q in L:
            if P < Q:
                for r in range(3):
                    p, q = L[P][r], L[Q][r]
                    d = sum(w for s, w in p.items() if s not in q)
                    for N in Ns:
                        tot = F(0)
                        for data in product(q, repeat=N):
                            a = b = F(1)
                            for s in data:
                                a *= p.get(s, 0)
                                b *= q[s]
                            tot += min(a, b)
                        cases += 1
                        equal += tot == (1 - d) ** N
    print(f"   n={n}, N in {Ns}: cases {cases}, equal {equal}")
print("2. One task beside a chain of 20 tasks (21 tasks), error at most 5%: necessary runs")
for name, d in (("random priorities", 1 / 21), ("step-by-step", 2.0**-20)):
    from math import log1p

    print("  ", name, ceil(log(10) / -log1p(-d)))
# With uniform sampling the conditional law under P on the shared support equals the law under Q.
# For d=1/21 and delta=1/20, the necessary condition becomes (20/21)**N <= 1/19.
N_uniform = ceil(log(19) / -log1p(-1 / 21))
assert F(20, 21) ** N_uniform <= F(1, 19) < F(20, 21) ** (N_uniform - 1)
print("   uniform (conditional bound)", N_uniform)
print("3. Orders on 4 tasks without the pattern a<c, b<c, b<d are exactly the series-parallel orders")


def sp(V, R):
    V = frozenset(V)
    if len(V) == 1:
        return True
    for m in range(1, (1 << len(V)) - 1):
        l = sorted(V)
        A = {l[i] for i in range(len(l)) if m >> i & 1}
        B = V - A
        x = sum((a, b) in R for a in A for b in B)
        y = sum((b, a) in R for a in A for b in B)
        if (x == len(A) * len(B) or (x == 0 and y == 0)) and sp(A, R) and sp(B, R):
            return True
    return False


for n in (4, 5):
    bad = k = s = 0
    for R in orders(n):
        k += 1
        N = any(
            {(a, c), (b, c), (b, d)} == {(u, v) for u, v in R if {u, v} <= {a, b, c, d}}
            for a, b, c, d in permutations(range(n), 4)
        )
        s += sp(range(n), R)
        bad += N == sp(range(n), R)
    print(f"   n={n}: orders {k}, series-parallel {s}, exceptions {bad}")
print(
    "4. Intersection: is it always a partial order that contains P, and is its error at most n(n-1)(1-p)^N? (n=4, N=2, exact)"
)
n = 4
N = 2
bad = 0
for R in orders(n):
    for law in laws(n, R):
        inc = [(x, y) for x in range(n) for y in range(n) if x != y and (x, y) not in R and (y, x) not in R]
        if not inc:
            continue
        p = min(sum(w for s, w in law.items() if s.index(x) < s.index(y)) for x, y in inc)
        err = F(0)
        for a, b in product(law, repeat=2):
            I = {
                (x, y)
                for x in range(n)
                for y in range(n)
                if a.index(x) < a.index(y) and b.index(x) < b.index(y)
            }
            bad += not R <= I or any((x, w) not in I for x, y in I for z, w in I if y == z)
            if I != set(R):
                err += law[a] * law[b]
        bad += err > n * (n - 1) * (1 - p) ** N
print("   violations", bad)
