"""Exact checks for the proof of Theorem 3.3 (Appendix A.2) and for the numbers of Section 5.3.

Usage: python3 theorem_3_3.py
"""

from itertools import permutations, product
from fractions import Fraction as F
from math import comb, log, log1p, ceil
from algorithm_example import h

# 1. the inequality 1{W=0} 2^D <= 1+D-W for all 24 orders of X1,X2,Y1,Y2
bad = 0
tight = 0
for X1, X2, Y1, Y2 in permutations(range(4)):
    W = (X1 > Y1) + (X2 > Y2)
    D = (X1 > Y2) + (X2 > Y1)
    l = 2**D if W == 0 else 0
    bad += l > 1 + D - W
    tight += l == 1 + D - W
print("inequality, 24 orders: violations", bad, ", equality in", tight)


# 2. exact values of E[1_F 4^(M qhat)] for small orders and small N, with M=floor(N/2). The proof says at most 1.
def ext(R, n):
    return [s for s in permutations(range(n)) if all(s.index(a) < s.index(b) for a, b in R)]


def test(name, R, n, pairs, Ns):
    E = ext(R, n)
    for x, y in pairs:
        pos = [(s.index(x) + 1, s.index(y) + 1) for s in E]
        cnt = {}
        for p in pos:
            cnt[p] = cnt.get(p, 0) + 1
        K = list(cnt)
        for N in Ns:
            if len(K) ** N > 3e6:
                continue
            M = N // 2
            t = 0.0
            tot = len(E) ** N
            meanq = F(0)
            H = {(a, b): h(n, a[0], b[1]) for a in K for b in K}
            for c in product(range(len(K)), repeat=N):
                r = [K[i] for i in c]
                w = 1
                for q in r:
                    w *= cnt[q]
                s = sum(H[r[i], r[j]] for i in range(N) for j in range(N) if i != j) / (N * (N - 1))
                meanq += w * s
                if all(q[0] < q[1] for q in r):
                    t += w * 4.0 ** float(M * s)
            within = F(sum(v for k, v in cnt.items() if k[0] > k[1]), len(E))
            print(
                f"{name}, pair {x},{y}, N={N}: E[1_F 4^(M qhat)] = {t/tot:.4f} (must be <=1), mean of qhat = {float(meanq/tot):.4f}, reversal within a run = {float(within):.4f}, equal: {meanq/tot==within}"
            )


test("two single tasks", [], 2, [(0, 1)], (2, 3, 4, 5, 6, 7))
test("chain of 2 and one task", [(0, 1)], 3, [(0, 2), (1, 2), (2, 0), (2, 1)], (2, 3, 4, 5))
test("chains 2+2", [(0, 1), (2, 3)], 4, [(0, 3), (0, 2), (1, 3), (3, 0)], (2, 3, 4))
test("chains 3+2", [(0, 1), (1, 2), (0, 2), (3, 4)], 5, [(0, 4), (2, 3), (1, 4)], (2, 3))
test("three single tasks", [], 3, [(0, 1)], (2, 3, 4, 5))
# 3. numbers
c = 0.735
print(
    "0.735*ln4 =",
    c * log(4),
    " 0.735*(3-ln4) =",
    c * (3 - log(4)),
    " smallest N: 24 ln 8 =",
    24 * log(8),
    " floor(51/2)/51 =",
    25 / 51,
)
for n in (10, 41):
    print(
        "n =",
        n,
        ", 12n ln(2n^2/0.05) =",
        12 * n * log(2 * n * n / 0.05),
        "->",
        ceil(12 * n * log(2 * n * n / 0.05)),
    )
p = F(sum(comb(24 + i, i) * 2 ** (4 - i) for i in range(5)), 2**29)
print("p =", p, "expected 27841/2^29:", p == F(27841, 2**29), float(p))
q = float(p)
print(
    "bound for 208 runs",
    1 - (1 - q) ** 208,
    "necessary runs",
    log(20) / -log1p(-q),
    ceil(log(20) / -log1p(-q)),
)
# 4. event (E1): the bound 1-1/u
print(
    "two parallel parts with a and c tasks: largest probability of one count of a-tasks in the first k positions, compared with 1-1/u"
)
bad = 0
eq = 0
for a in range(1, 12):
    for c in range(1, 12):
        u = a + c
        for k in range(1, u):
            p = max(
                F(comb(k, j) * comb(u - k, a - j), comb(u, a))
                for j in range(max(0, a - (u - k)), min(a, k) + 1)
            )
            bad += p > 1 - F(1, u)
            eq += p == 1 - F(1, u)
print("violations", bad, ", equal", eq)
