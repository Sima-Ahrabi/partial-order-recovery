"""Section S7, genome workflow: checks the answers of cpp/inductive_miner_genome.cpp on the same samples.

1. The function imbase of inductive_miner.py works with the 41 single tasks and not with chains.
2. The Inductive Miner of the public library pm4py (only if it is installed: pip install pm4py; license AGPL v3).
3. If the miner is correct, intersection must be correct, too.
Usage: ./inductive_miner_genome print 50 0 1037 | python3 check_inductive_miner.py
"""

import contextlib
import io
import sys
import warnings
from collections import defaultdict

import inductive_miner as im

try:
    warnings.filterwarnings("ignore")
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        import pandas as pd
        import pm4py
        from pm4py.algo.discovery.inductive import algorithm
        from pm4py.objects.process_tree.obj import Operator
except ImportError:
    pm4py = None


def reach(V, E):  # faster than the version in inductive_miner.py, same result
    out = defaultdict(list)
    for p, q in E:
        out[p].append(q)
    R = {}
    for v in V:
        seen, stack = set(), [v]
        while stack:
            for q in out[stack.pop()]:
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        R[v] = seen
    return R


im.reach = reach
LAST = ["last1", "last2", "last3", "last4"]


def sequence(word):  # the 41 tasks of a run
    k = defaultdict(int)
    s = ["first"]
    for c in word:
        k[c] += 1
        s.append(f"chain{c}_{k[c]}")
    return tuple(s + LAST)


CHAINS = [[f"chain{c}_{i}" for i in range(1, 5)] for c in range(9)]
INNER = [x for c in CHAINS for x in c]
TRUE = {("first", y) for y in INNER + LAST} | {(x, y) for x in INNER for y in LAST}
TRUE |= {(c[i], c[j]) for c in CHAINS + [LAST] for i in range(4) for j in range(i + 1, 4)}


def order(tree):  # tasks and dependencies of a process tree; None if it contains more than sequence and parallel
    if tree.operator is None:
        return None if tree.label is None else ({tree.label}, set())
    if tree.operator not in (Operator.SEQUENCE, Operator.PARALLEL):
        return None
    parts = [order(c) for c in tree.children]
    if None in parts:
        return None
    D = set().union(*(d for _, d in parts))
    if tree.operator == Operator.SEQUENCE:
        for i in range(len(parts)):
            for j in range(i + 1, len(parts)):
                D |= {(x, y) for x in parts[i][0] for y in parts[j][0]}
    return set().union(*(t for t, _ in parts)), D


def pm4py_correct(runs):
    rows = [(str(i), a, pd.Timestamp(j, unit="s")) for i, s in enumerate(runs) for j, a in enumerate(s)]
    log = pd.DataFrame(rows, columns=["case:concept:name", "concept:name", "time:timestamp"])
    tree = algorithm.apply(
        log, parameters={"noise_threshold": 0.0, "multi_processing": False}, variant=algorithm.Variants.IM
    )
    result = order(tree)
    return result is not None and result[1] == TRUE


samples = right = bad_imbase = bad_pm4py = bad_intersection = 0
lines = iter(sys.stdin)
for head in lines:
    _, N, answer = head.split()
    words = [next(lines).strip() for _ in range(int(N))]
    answer = answer == "1"
    runs = [sequence(w) for w in words]
    samples += 1
    right += answer
    bad_imbase += (im.imbase(runs) == TRUE) != answer
    if pm4py:
        bad_pm4py += pm4py_correct(runs) != answer
    pairs = {(a, b) for w in words for a in "012345678" for b in "012345678" if w.rfind(a) < w.find(b)}
    bad_intersection += answer and len(pairs) < 72
text = f"{bad_pm4py} different answers" if pm4py else "not installed"
print(
    f"{samples} samples, miner correct in {right}. imbase: {bad_imbase} different answers. pm4py: {text}. "
    f"Miner correct but intersection wrong: {bad_intersection}."
)
