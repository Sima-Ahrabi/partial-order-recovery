"""Section S1: exact smallest number of runs for the two orders of Section 2, with error at most 5% on both.

A run is described by the number j of chain tasks before x. The likelihood ratios Q/P take few values, so the
best test can be computed directly.
Usage: python3 two_orders_exact.py
"""

from fractions import Fraction as F
from math import comb, lgamma, exp, log, log1p


def laws(rule, k):
    if rule == "uniform":
        P = [F(1, k + 1)] * (k + 1)
        Q = [F(1, k)] * k + [F(0)]
    if rule == "random priorities":
        P = [F(1, (j + 1) * (j + 2)) for j in range(k)] + [F(1, k + 1)]
        Q = P[: k - 1] + [F(1, k), F(0)]
    if rule == "step-by-step":
        P = [F(1, 2 ** (j + 1)) for j in range(k)] + [F(1, 2**k)]
        Q = P[: k - 1] + [F(1, 2 ** (k - 1)), F(0)]
    assert sum(P) == sum(Q) == 1
    return P, Q


def best(rule, k, N):
    P, Q = laws(rule, k)
    a = [(p, q) for p, q in zip(P, Q) if q]  # common support
    r = max(q / p for p, q in a)
    p0 = float(sum(p for p, q in a if q / p != r))
    p1 = float(sum(p for p, q in a if q / p == r))
    r0 = min(q / p for p, q in a)
    if r == r0:
        p0 = 0.0
    items = []  # (mass under P, mass under Q) by number M of runs with the large ratio
    for M in range(N + 1):
        if p0 == 0 and M < N:
            continue
        lp = (
            lgamma(N + 1)
            - lgamma(M + 1)
            - lgamma(N - M + 1)
            + (M * log(p1))
            + ((N - M) * log(p0) if N > M else 0)
        )
        if lp < -60 and M > 5:
            break
        items.append((exp(lp), exp(lp + M * log(float(r)) + (N - M) * log(float(r0)))))
    eP = sum(p for p, q in items)
    eQ = 0.0
    for p, q in items:
        if eQ + q >= eP - p:
            lam = (eP - eQ) / (p + q)
            return eP - lam * p
        eP -= p
        eQ += q
    return max(eP, eQ)


def smallest(rule, k):
    lo, hi = 1, 2
    while best(rule, k, hi) > 0.05:
        hi *= 2
    while lo < hi:
        m = (lo + hi) // 2
        if best(rule, k, m) <= 0.05:
            hi = m
        else:
            lo = m + 1
    return lo


for k in (2, 3, 4, 5, 19):
    print("chain of", k, {r: smallest(r, k) for r in ("uniform", "random priorities", "step-by-step")})
for r in ("uniform", "random priorities"):
    n = smallest(r, 19)
    print(
        r,
        "best error with",
        n - 1,
        "runs",
        round(best(r, 19, n - 1), 5),
        " with",
        n,
        "runs",
        round(best(r, 19, n), 5),
    )
