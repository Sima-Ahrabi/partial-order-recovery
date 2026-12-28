"""Section 5.3: all nine valid sequences of the seven-task expert order, given to both methods.

Usage: python3 cloud_failure.py REPO
"""

from itertools import permutations
from pathlib import Path
import json
import sys
from algorithm_example import intersection, recover


def main(root):
    path = root / "data/cloud_iac_dataset/ground_truth/dual_zone_ecs_slb.json"
    edges = set(map(tuple, json.loads(path.read_text())["edges"]))
    tasks = sorted({t for pair in edges for t in pair})
    assert len(tasks) == 7
    truth = set(edges)
    for t in tasks:
        truth |= {(x, y) for x in tasks for y in tasks if (x, t) in truth and (t, y) in truth}
    sequences = [p for p in permutations(tasks) if all(p.index(x) < p.index(y) for x, y in edges)]
    trace = []
    estimate = recover(sequences, trace)
    common = intersection(sequences)
    print(path.stem, "tasks", len(tasks), "valid sequences", len(sequences))
    print("Required ordered pairs", len(truth), "intersection", len(common), "Algorithm 3.2", len(estimate))
    print("Missing", sorted(truth - estimate), "extra", sorted(estimate - truth))
    for weights, t, groups in trace:
        print("Groups", sorted(sorted(group) for group in groups))
        for pair, value in sorted(weights.items()):
            print(pair, value)
    assert len(sequences) == 9 and len(truth) == 16 and common == truth
    assert estimate == truth - {("CreateVSwitch", "RunInstances")}


if __name__ == "__main__":
    main(Path(sys.argv[1]))
