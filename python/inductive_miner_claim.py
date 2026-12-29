"""Section S7, first claim: whenever the Inductive Miner of 2013 is correct, so are intersection and Algorithm 3.2.

Random partial orders with 3 to 7 tasks, series-parallel or not, and random samples of 2 to 200 valid sequences.
Usage: python3 inductive_miner_claim.py [SAMPLES]     (default 20000)
"""

import random
import sys
from collections import Counter

from algorithm_example import intersection, recover
from inductive_miner import imbase


def series_parallel(tasks, g):  # random series-parallel order as a set of dependencies
    if len(tasks) == 1:
        return set()
    k = g.randrange(1, len(tasks))
    A, B = tasks[:k], tasks[k:]
    D = series_parallel(A, g) | series_parallel(B, g)
    return D | {(x, y) for x in A for y in B} if g.random() < 0.5 else D


def closure(D, tasks):
    D = set(D)
    for z in tasks:
        for x in tasks:
            for y in tasks:
                if (x, z) in D and (z, y) in D:
                    D.add((x, y))
    return D


def has_pattern_N(D, tasks):  # u1<v1, u2<v1, u2<v2 and no other dependency among the four tasks
    inc = lambda x, y: x != y and (x, y) not in D and (y, x) not in D
    return any(
        (u1, v1) in D and (u2, v1) in D and (u2, v2) in D and inc(u1, u2) and inc(v1, v2) and inc(u1, v2)
        for u1 in tasks
        for u2 in tasks
        for v1 in tasks
        for v2 in tasks
    )


def run(D, tasks, rule, g):  # step-by-step sampling or random priorities
    left = list(tasks)
    pr = {x: g.random() for x in tasks}
    s = []
    while left:
        free = [x for x in left if not any((y, x) in D for y in left)]
        x = g.choice(free) if rule else max(free, key=pr.get)
        left.remove(x)
        s.append(x)
    return tuple(s)


if __name__ == "__main__":
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    g = random.Random(2026)
    count = Counter()
    for _ in range(samples):
        n = g.randrange(3, 8)
        tasks = list(range(n))
        g.shuffle(tasks)
        if g.random() < 0.75:
            P = series_parallel(tasks, g)
        else:
            q = g.choice((0.2, 0.35, 0.5))
            P = closure({(tasks[i], tasks[j]) for i in range(n) for j in range(i + 1, n) if g.random() < q}, tasks)
        rule = g.randrange(2)
        S = [run(P, tasks, rule, g) for _ in range(g.choice((2, 3, 5, 8, 12, 20, 40, 80, 200)))]
        miner, inter = imbase(S) == P, intersection(S) == P
        # the exact fractions of Algorithm 3.2 are slow for many runs, so it is tested for at most 20 runs
        algorithm = recover(S) == P if len(S) <= 20 else None
        count["samples"] += 1
        count["order not series-parallel"] += has_pattern_N(P, tasks)
        count["miner correct"] += miner
        count["intersection correct"] += inter
        count["miner correct, intersection wrong"] += miner and not inter
        count["miner correct, order not series-parallel"] += miner and has_pattern_N(P, tasks)
        if algorithm is not None:
            count["samples with at most 20 runs"] += 1
            count["  miner correct"] += miner
            count["  intersection correct"] += inter
            count["  Algorithm 3.2 correct"] += algorithm
            count["  intersection correct, Algorithm 3.2 wrong, order series-parallel"] += (
                inter and not algorithm and not has_pattern_N(P, tasks)
            )
    for k in count:
        print(f"{k}: {count[k]}")
