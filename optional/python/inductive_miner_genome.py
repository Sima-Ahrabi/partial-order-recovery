"""Optional comparison for Section 5.2: the Inductive Miner of 2013 on the genome workflow, uniform runs.

Uses the function imbase of inductive_miner.py (own implementation of the sequence and parallel cuts).
The order: a first task, nine parallel chains of four tasks, and a chain of four last tasks (41 tasks).
Usage: python3 inductive_miner_genome.py [SAMPLES]     (default 400)
"""

import random
import sys

import inductive_miner as im


def reach(V, E):  # faster than the version in inductive_miner.py, same result
    out = {v: [] for v in V}
    for p, q in E:
        out[p].append(q)
    R = {}
    for v in V:
        seen = set()
        stack = [v]
        while stack:
            for q in out[stack.pop()]:
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        R[v] = seen
    return R


im.reach = reach
FIRST = [("first", 0)]
LAST = [("last", i) for i in range(4)]
CHAINS = [(f"chain{c}", i) for c in range(9) for i in range(4)]


def true_order():
    D = {(x, y) for x in FIRST for y in CHAINS + LAST} | {(x, y) for x in CHAINS for y in LAST}
    D |= {(x, y) for x in CHAINS for y in CHAINS if x[0] == y[0] and x[1] < y[1]}
    return D | {(LAST[i], LAST[j]) for i in range(4) for j in range(i + 1, 4)}


def run(g):  # uniform valid sequence: a uniform interleaving of the nine chains
    word = [c for c in range(9) for _ in range(4)]
    g.shuffle(word)
    done = [0] * 9
    s = list(FIRST)
    for c in word:
        s.append((f"chain{c}", done[c]))
        done[c] += 1
    return tuple(s + LAST)


if __name__ == "__main__":
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    true = true_order()
    g = random.Random(29)
    for N in (26, 507, 800, 900, 1000, 1050, 1100, 1200):
        ok = sum(im.imbase([run(g) for _ in range(N)]) == true for _ in range(samples))
        print(f"{N} uniform runs, {samples} samples: Inductive Miner correct in {100 * ok / samples:.1f}%", flush=True)
