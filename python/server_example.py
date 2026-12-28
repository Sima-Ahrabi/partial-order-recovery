"""Figure 1: starting a server in the cloud. Exact probabilities and a test on the simulator.

Usage: python3 server_example.py REPO
"""

import sys, json, glob, collections
from itertools import permutations
from fractions import Fraction as F
import random
from cloud_runs import root, closure, enforced, one_run

S = {
    "N": "CreateVpc",
    "S": "CreateVSwitch",
    "F": "CreateSecurityGroup",
    "R": "AuthorizeSecurityGroup",
    "V": "RunInstances",
}
back = {v: k for k, v in S.items()}
need = {"N": set(), "S": {"N"}, "F": {"N"}, "R": {"N", "F"}, "V": {"N", "S", "F", "R"}}
d = json.load(open(root + "/data/cloud_iac_dataset/ground_truth/simple_ecs.json"))
P = closure(sorted(S.values()), d["edges"])
assert {k: {back[x] for x in P[S[k]]} for k in S} == need
print("order = experts = figure")
T, _ = enforced(sorted(S.values()))
assert T == P
print("order = simulator")
ext = [p for p in permutations("NSFRV") if all(need[x] <= set(p[:i]) for i, x in enumerate(p))]
uni = {"".join(p): F(1, len(ext)) for p in ext}


def play(need, pr):
    o = ""
    while len(o) < 5:
        o += max((x for x in need if x not in o and need[x] <= set(o)), key=pr.get)
    return o


pri = collections.Counter()
for p in permutations(range(5)):
    pri[play(need, dict(zip("NSFRV", p)))] += F(1, 120)
step = collections.Counter()


def go(o, q):
    if len(o) == 5:
        step[o] += q
        return
    a = [x for x in need if x not in o and need[x] <= set(o)]
    for x in a:
        go(o + x, q / len(a))


go("", F(1))
R = 60000
sim = {r: collections.Counter() for r in ("priority", "step")}
for r in sim:
    g = random.Random("example" + r)
    for _ in range(R):
        sim[r]["".join(back[a] for a in one_run(sorted(S.values()), r, g)[0])] += 1
print("sequence uniform step priority | simulator: step priority")
for s in uni:
    print(s, uni[s], step[s], pri[s], "|", round(sim["step"][s] / R, 3), round(sim["priority"][s] / R, 3))
print(
    "firewall before subnet:",
    *[sum(q for s, q in D.items() if s.index("F") < s.index("S")) for D in (uni, step, pri)]
)
c = collections.Counter()
for f in glob.glob(root + "/data/cloud_iac_dataset/traces/trace_*.json"):
    t = json.load(open(f))
    q = t["action_sequence"]
    c[t["intent"]["intent_type"], q.index("CreateVSwitch") < q.index("CreateSecurityGroup")] += 1
print("real agents, subnet before firewall:", dict(c))
