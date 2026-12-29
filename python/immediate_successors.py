"""Section S7, table for the genome workflow: how often is a task of one chain immediately followed by a task of another?

Two chains of four tasks (exact, from all 70 sequences) and nine chains of four tasks (simulation), for the three rules.
Usage: python3 immediate_successors.py [RUNS]     (default 150000 runs for each rule)
"""

import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations

RULES = ("uniform", "step-by-step", "random priorities")
EVENTS = {(4, 1): "last task of A, then first task of B", (1, 4): "first task of A, then last task of B"}


def immediate(word):  # word: the chain of each task; pairs (chain, position, next chain, position)
    k = Counter()
    before = None
    out = []
    for c in word:
        k[c] += 1
        if before and before[0] != c:
            out.append((*before, c, k[c]))
        before = (c, k[c])
    return out


def draw(chains, rule, g):
    if rule == 0:
        w = [c for c in range(chains) for _ in range(4)]
        g.shuffle(w)
        return w
    pr = [[g.random() for _ in range(4)] for _ in range(chains)]
    k = [0] * chains
    w = []
    while len(w) < 4 * chains:
        free = [c for c in range(chains) if k[c] < 4]
        c = g.choice(free) if rule == 1 else max(free, key=lambda c: pr[c][k[c]])
        k[c] += 1
        w.append(c)
    return w


def exact():  # probability of each of the 70 sequences of two chains (0 = A, 1 = B)
    words = [tuple(0 if i in s else 1 for i in range(8)) for s in combinations(range(8), 4)]
    step = {}
    for w in words:
        p, k = F(1), [0, 0]
        for c in w:
            if max(k) < 4:  # both chains are still open: a fair choice
                p /= 2
            k[c] += 1
        step[w] = p
    count = Counter()
    for r in permutations(range(8)):  # r[0:4] priorities of A, r[4:8] priorities of B
        k = [0, 0]
        w = []
        while len(w) < 8:
            c = 0 if k[1] == 4 or (k[0] < 4 and r[k[0]] > r[4 + k[1]]) else 1
            k[c] += 1
            w.append(c)
        count[tuple(w)] += 1
    return [{w: F(1, 70) for w in words}, step, {w: F(n, 40320) for w, n in count.items()}]


if __name__ == "__main__":
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 150000
    g = random.Random(1)
    for rule, D in enumerate(exact()):
        assert sum(D.values()) == 1
        c = Counter()
        for _ in range(R):
            for a, i, b, j in immediate(draw(9, rule, g)):
                c[i, j] += 1
        for (i, j), name in EVENTS.items():
            two = sum(p for w, p in D.items() if (0, i, 1, j) in immediate(w))
            print(f"{RULES[rule]}, {name}: two chains {two}, nine chains {c[i, j] / R / 72:.5f}")
