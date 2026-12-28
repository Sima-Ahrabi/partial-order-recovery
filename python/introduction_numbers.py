"""Numbers of the introduction: agent runs, smallest probabilities, sufficient and necessary runs.

Usage: python3 introduction_numbers.py REPO     (REPO: path of the agent repository, see data/README.md)
"""

import json, glob, os, sys, collections
from math import comb, log, ceil, log1p, floor
from itertools import permutations
from functools import lru_cache
from fractions import Fraction as F

print("1. Agent data")
root = os.path.join(sys.argv[1], "data/cloud_iac_dataset")
E = {}
for f in glob.glob(root + "/ground_truth/*.json"):
    E[os.path.basename(f)[:-5]] = json.load(open(f))["edges"]
runs = [json.load(open(f)) for f in glob.glob(root + "/traces/trace_*.json")]
first = collections.Counter()
full = 0
for t in runs:
    q = t["action_sequence"]
    n = t["intent"]["intent_type"]
    full += {x for e in E[n] for x in e} <= set(q)
    first[n, "subnet" if q.index("CreateVSwitch") < q.index("CreateSecurityGroup") else "firewall"] += 1
print("   runs:", len(runs), " runs with all tasks of the expert order:", full)
low = 1
for n in sorted(E):
    V = sorted({x for e in E[n] for x in e})
    ix = {v: i for i, v in enumerate(V)}
    pre = [0] * len(V)
    end = (1 << len(V)) - 1
    for a, b in E[n]:
        pre[ix[b]] |= 1 << ix[a]
    s, g = ix["CreateVSwitch"], ix["CreateSecurityGroup"]
    av = lambda m: [i for i in range(len(V)) if not m >> i & 1 and pre[i] & ~m == 0]

    @lru_cache(None)
    def cnt(m):
        return 1 if m == end else sum(cnt(m | 1 << i) for i in av(m))

    @lru_cache(None)
    def p(m, uni):  # probability that the firewall comes before the subnet
        if m >> g & 1 or m >> s & 1:
            return F(m >> g & 1)
        a = av(m)
        return sum((F(cnt(m | 1 << i), cnt(m)) if uni else F(1, len(a))) * p(m | 1 << i, uni) for i in a)

    pr = F(1, 2)
    assert pre[s] == pre[g]  # random priorities: both become available together, so 1/2 by symmetry
    low = min(low, p(0, True), p(0, False), pr)
    print(
        f'   {n:22s} firewall first: uniform {float(p(0,True)):.3f}, step-by-step {float(p(0,False)):.3f}, random-priority {float(pr):.3f}; agents {first[n,"firewall"]} of {first[n,"firewall"]+first[n,"subnet"]}'
    )
print("   smallest probability:", round(float(low), 4))

print(
    "2. C_n between 2^n/(n+1) and 2^n for n<=200:",
    all(2**n <= (n + 1) * comb(n, n // 2) <= (n + 1) * 2**n for n in range(1, 201)),
)


def orders(n):  # all partial orders for which 0,1,...,n-1 is a valid sequence
    P = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for m in range(1 << len(P)):
        R = {P[i] for i in range(len(P)) if m >> i & 1}
        if all((a, d) in R for a, b in R for c, d in R if b == c):
            yield R


print("3. Smallest probability that y is before x, for unrelated x and y, over all partial orders (exact)")
for n in (2, 3, 4, 5):
    u = st = pr = F(1)
    k = 0
    for R in orders(n):
        k += 1
        need = [{a for a, b in R if b == j} for j in range(n)]
        ext = [q for q in permutations(range(n)) if all(q.index(a) < q.index(b) for a, b in R)]
        S = {}

        def go(o, w):
            if len(o) == n:
                S[o] = w
                return
            a = [x for x in range(n) if x not in o and need[x] <= set(o)]
            for x in a:
                go(o + (x,), w / len(a))

        go((), F(1))
        Q = collections.Counter()
        for r in permutations(range(n)):
            o = ()
            while len(o) < n:
                o += (max((x for x in range(n) if x not in o and need[x] <= set(o)), key=lambda x: r[x]),)
            Q[o] += 1
        tot = sum(Q.values())
        for x in range(n):
            for y in range(n):
                if x != y and (x, y) not in R and (y, x) not in R:
                    f = [q for q in ext if q.index(y) < q.index(x)]
                    u = min(u, F(len(f), len(ext)))
                    st = min(st, sum(S[q] for q in f))
                    pr = min(pr, F(sum(Q[q] for q in f), tot))
    print(
        f"   n={n}, {k} orders: uniform {u} (1/C_n = 1/{comb(n,n//2)}), step-by-step {st} (1/2^(n-1) = 1/{2**(n-1)}), random-priority {pr} (1/n = 1/{n})"
    )

print("4. Runs at 95%: enough / necessary")
for n in (10, 20, 30):
    C = comb(n, n // 2)
    d = 0.05
    k = -(-n // 2)
    m = n // 2
    print(
        f"   n={n}: uniform, series-parallel enough {ceil(12*n*log(2*n*n/d))} | uniform, all: enough {ceil(C*log(n*n/d))}, necessary {ceil((C-1)*log(19))} | step: enough {2**(n+1)}, necessary {ceil(log(10)/-log1p(-2.0**-(n-1)))} | priorities: enough {ceil(n*log(n/d))}, necessary {max(floor(k/4*log(m))+1,ceil((n-1)*log(10)))} | every scheduler: necessary {ceil(F(19*n,20))-1}"
    )
