"""Section S4: does the answer of the simulator depend only on the set of completed tasks?

Random runs of all six scenarios. At every step, all remaining tasks are tested, and the answer is compared with the
inferred order.
Usage: python3 cloud_histories.py REPO [runs per scenario]
"""

import sys, json, glob, os, random

runs = int(sys.argv[2]) if len(sys.argv) > 2 else 200
sys.argv = sys.argv[:2]
from cloud_runs import root, enforced, call, reset

tot = 0
for f in sorted(glob.glob(root + "/data/cloud_iac_dataset/ground_truth/*.json")):
    d = json.load(open(f))
    name = os.path.basename(f)[:-5]
    V = sorted({x for e in d["edges"] for x in e})
    need, _ = enforced(V)
    bad = c = 0
    H = set()
    for r in range(runs):
        g = random.Random(f"{name}-{r}")
        o = []
        while len(o) < len(V):
            left = [a for a in V if a not in o]
            for (
                a
            ) in (
                left
            ):  # a fresh copy of this history for every test, because an accepted call changes the state
                reset()
                b = {}
                for x in o:
                    assert call(b, x) is None
                bad += (call(b, a) is None) != (need[a] <= set(o))
                c += 1
            o.append(g.choice([a for a in left if need[a] <= set(o)]))
            H.add(tuple(o))
    tot += c
    print(
        f"{name}: runs {runs}, different histories {len(H)}, tested calls {c}, answers that differ from the enforced order {bad}",
        flush=True,
    )
print("all tested calls", tot)
