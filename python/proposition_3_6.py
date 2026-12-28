"""Exact checks for Proposition 3.6 (one lower bound for two rules) and for the lower bound in Theorem 3.7.

Family: chain c_1<...<c_k, tasks x_1..x_m, dependencies x_i<c_k for i in S, S uniformly random.
Usage: python3 proposition_3_6.py
"""

from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import comb, log, exp, sqrt, floor
from collections import Counter, defaultdict


def law(rule, n, need):
    c = Counter()
    if rule == "uniform":
        for q in permutations(range(n)):
            if all(q.index(a) < q.index(b) for b in range(n) for a in need[b]):
                c[q] += 1
    else:
        for r in permutations(range(n)):
            o = ()
            while len(o) < n:
                o += (max((x for x in range(n) if x not in o and need[x] <= set(o)), key=lambda x: r[x]),)
            c[o] += 1
    t = sum(c.values())
    return {q: F(v, t) for q, v in c.items()}


def formula(n, k, m, N):  # average over S of Pr[every free task is seen after c_k], exact
    tot = F(0)
    for f in range(m + 1):
        r = n - f
        tot += comb(m, f) * sum((-1) ** t * comb(f, t) * F(r, r + t) ** N for t in range(f + 1))
    return tot / 2**m


print(
    "1. Best possible average success over the family (all data, exact) compared with the formula in the proof"
)
for n, Ns in ((4, (1, 2, 3)), (5, (1, 2)), (6, (1,))):
    k = -(-n // 2)
    m = n // 2
    for rule in ("uniform", "random priorities"):
        L = []
        for s in range(2**m):
            need = [set() for _ in range(n)]
            for i in range(1, k):
                need[i] = set(range(i))
            need[k - 1] |= {k + i for i in range(m) if s >> i & 1}
            L.append(law(rule, n, need))
        for N in Ns:
            keys = list(set().union(*L))
            best = F(0)
            # data types: best success = average over data of the largest likelihood
            vec = [tuple(l.get(q, F(0)) for l in L) for q in keys]
            cnt = Counter(vec)
            d = {tuple([F(1)] * len(L)): 1}
            for _ in range(N):
                e = Counter()
                for a, ca in d.items():
                    for b, cb in cnt.items():
                        e[tuple(x * y for x, y in zip(a, b))] += ca * cb
                d = e
            best = sum(max(a) * c for a, c in d.items()) / 2**m
            print(
                f"   n={n} N={N} {rule:18s} best {best} formula {formula(n,k,m,N)} equal {best==formula(n,k,m,N)}"
            )
print(
    "2. The bound in the proposition: exact best average success at N = floor((k/4) ln m), compared with 1/2+exp(-sqrt(m)/2)/2"
)
for n in (4, 8, 16, 32, 64):
    k = -(-n // 2)
    m = n // 2
    N = floor(k / 4 * log(m))
    print(
        f"   n={n} N={N} exact {float(formula(n,k,m,N)) if N else 1/2**m:.5f} bound {0.5+exp(-sqrt(m)/2)/2:.4f}"
    )
print("   smallest N with exact best average success at least 95%:")
for n in (8, 16, 32, 64):
    k = -(-n // 2)
    m = n // 2
    lo, hi = 1, 1
    while formula(n, k, m, hi) < F(19, 20):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if formula(n, k, m, mid) >= F(19, 20):
            hi = mid
        else:
            lo = mid + 1
    print(
        f"   n={n}: {lo}  (n ln n = {n*log(n):.0f}, theorem for uniform sampling asks {12*n*log(40*n*n):.0f}, random priorities {n*log(20*n):.0f})"
    )
print("3. Theorem 3.7: two chains with one cross dependency, number of violating sequences")
for n in (4, 5, 6, 7, 8, 9):
    h = n // 2
    g = n - h
    v = 0
    for pos in combinations(range(n), h):  # positions of the a-chain; Q requires a_1 before b_g
        b = [i for i in range(n) if i not in pos]
        v += pos[0] > b[-1]
    print(f"   n={n}: C_n={comb(n,h)}, violating {v}")
