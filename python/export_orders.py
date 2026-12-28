"""Writes the workflow orders and the six expert orders to a text file for real_orders.cpp.

Each order: name, number of tasks, series-parallel (1/0), then the predecessors of every task.
Usage: python3 export_orders.py WFROOT REPO/data/cloud_iac_dataset orders.txt
"""

import sys, glob, json, os
import workflow_orders as w

root, agents, out = sys.argv[1:4]
L = []
for f in sorted(glob.glob(agents + "/ground_truth/*.json")):
    d = json.load(open(f))
    V = sorted({x for e in d["edges"] for x in e})
    ix = {v: i for i, v in enumerate(V)}
    L.append(("agent:" + os.path.basename(f)[:-5], len(V), {(ix[a], ix[b]) for a, b in d["edges"]}))
for p in sorted(glob.glob(root + "/**/*.json", recursive=True)):
    if os.path.getsize(p) > 8e6:
        continue
    try:
        names, E, d = w.load(p)
    except Exception:
        continue
    if 5 <= len(names) <= 600:
        L.append((p[len(root) :].strip("/"), len(names), E))
seen = set()
k = 0
with open(out, "w") as g:
    for name, n, E in L:
        pr = w.closure(n, E)
        if pr is None:
            continue
        key = (n, tuple(sorted((bin(x).count("1")) for x in pr)), len(E))
        if key in seen and not name.startswith("agent:"):
            continue  # same size, same number of edges and same numbers of predecessors: keep one
        seen.add(key)
        k += 1
        g.write(f"{name} {n} {int(w.is_sp(n,pr))}\n")
        for i in range(n):
            q = [j for j in range(n) if pr[i] >> j & 1]
            g.write(" ".join(map(str, [len(q)] + q)) + "\n")
print(k, "orders written of", len(L))
