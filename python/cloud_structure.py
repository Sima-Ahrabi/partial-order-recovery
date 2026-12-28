"""The six expert orders: series-parallel, or with an induced pattern N?

The pattern is searched in the transitive closure. A recursive decomposition gives a second answer.
Usage: python3 cloud_structure.py REPO
"""

import json
from itertools import permutations
from pathlib import Path
import sys


def components(items, adjacent):
    todo = set(items)
    parts = []
    while todo:
        seed = todo.pop()
        block = {seed}
        stack = [seed]
        while stack:
            x = stack.pop()
            neighbors = {y for y in todo if adjacent(x, y)}
            stack.extend(neighbors)
            block.update(neighbors)
            todo -= neighbors
        parts.append(block)
    return parts


def is_sp(tasks, rel):
    if len(tasks) == 1:
        return True
    for test in (True, False):
        blocks = components(tasks, lambda a, b: ((a, b) in rel or (b, a) in rel) == test)
        if len(blocks) > 1:
            return all(is_sp(group, rel) for group in blocks)
    return False


def check(path):
    data = json.loads(path.read_text())
    rel = set(map(tuple, data["edges"]))
    tasks = sorted({t for edge in rel for t in edge})
    for t in tasks:
        rel |= {(a, b) for a in tasks for b in tasks if (a, t) in rel and (t, b) in rel}
    assert not any((t, t) in rel for t in tasks)
    first = None
    for a, b, c, d in permutations(tasks, 4):
        four = {a, b, c, d}
        if {(u, v) for u, v in rel if u in four and v in four} == {(a, c), (b, c), (b, d)}:
            first = (a, b, c, d)
            break
    assert is_sp(tasks, rel) == (first is None)
    print(path.stem, len(tasks), len(rel), "series-parallel" if first is None else first)


if __name__ == "__main__":
    paths = sorted((Path(sys.argv[1]) / "data/cloud_iac_dataset/ground_truth").glob("*.json"))
    assert len(paths) == 6
    print("Expert order, task labels, transitive relations, series-parallel or induced N as (a,b,c,d)")
    for p in paths:
        check(p)
