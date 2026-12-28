"""Section S7, chains of 5 tasks: exact number of uniform runs for 95% success of the Inductive Miner of 2013.

Whole numbers only. The miner is correct exactly when all 50 directly-follows pairs between the chains were seen.
Usage: python3 miner_1098.py
"""

from itertools import combinations
from fractions import Fraction as F
from math import comb
from collections import Counter

k = 5
S = []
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
    S.append(s)
rel = [(("a", i), ("b", j)) for i in range(1, k + 1) for j in range(1, k + 1)]
rel += [(y, x) for x, y in rel]
ix = {r: i for i, r in enumerate(rel)}
M = [sum(1 << ix[p] for p in zip(s, s[1:]) if p in ix) for s in S]
cnt = [sum(m >> i & 1 for m in M) for i in range(len(rel))]
print(
    len(S),
    "sequences,",
    len(rel),
    "relations; number of sequences for each relation:",
    sorted(Counter(cnt).items()),
)
rare = [r for r, c in zip(rel, cnt) if c == 1]
rs = [next(n for n, m in enumerate(M) if m >> ix[r] & 1) for r in rare]
for r, n in zip(rare, rs):
    print(
        "  ",
        r[0][0] + str(r[0][1]),
        "->",
        r[1][0] + str(r[1][1]),
        "only in",
        " ".join(c + str(i) for c, i in S[n]),
    )
print("  different sequences:", len(set(rs)) == 4)


def P(N):
    return sum((-1) ** j * comb(4, j) * F(252 - j, 252) ** N for j in range(5))


def low(N):
    return P(N) - 46 * F(247, 252) ** N


for N in (925, 1097, 1098):
    print(N, "lower", float(low(N)), "upper", float(P(N)))
print(
    "upper bound at 1097 below 0.95:",
    P(1097) < F(95, 100),
    "; lower bound at 1098 at least 0.95:",
    low(1098) >= F(95, 100),
)
print(
    "intersection: 924",
    float(1 - 2 * F(251, 252) ** 924 + F(250, 252) ** 924),
    " 925",
    float(1 - 2 * F(251, 252) ** 925 + F(250, 252) ** 925),
)
# Is the bound monotone? The success probability grows with N because more runs can only add relations.
# Cross-check using partial sums for the rarest relations.
# relations with few sequences: inclusion-exclusion over the relations that occur in at most 5 sequences
few = [i for i, c in enumerate(cnt) if c <= 5]
print("relations with at most 5 sequences:", len(few))
from itertools import combinations as C


def exact_few(N, depth=4):  # alternating inclusion-exclusion bounds
    t = F(0)
    out = []
    for d in range(depth + 1):
        s = F(0)
        for c in C(few, d):
            m = sum(1 << i for i in c)
            miss = sum(1 for x in M if x & m)
            s += F(252 - miss, 252) ** N
        t += (-1) ** d * s
        out.append(float(t))
    return out


print("partial sums at 1098:", exact_few(1098))
# general k: relations that occur in one sequence only, and the smallest number for the others
for k2 in (3, 4, 5, 6, 7, 8):
    A = []
    for pos in combinations(range(2 * k2), k2):
        s = []
        i = j = 0
        p0 = set(pos)
        for p in range(2 * k2):
            if p in p0:
                i += 1
                s.append(i)
            else:
                j += 1
                s.append(-j)
        A.append(s)
    c = Counter(p for s in A for p in zip(s, s[1:]) if p[0] * p[1] < 0)
    v = sorted(c.values())
    print(
        "k",
        k2,
        "sequences",
        len(A),
        "relations",
        len(c),
        "seen once",
        v.count(1),
        "next smallest",
        [x for x in v if x > 1][0],
    )
