"""Exact check of Lemma 3.5 for all series-parallel orders with up to eight tasks.

One representative per unlabeled shape is enough. Shapes are built by binary composition. Linear extensions and
positions are counted by a dynamic program.
Usage: python3 lemma_3_5.py
"""

from functools import lru_cache
from fractions import Fraction
from math import comb

LEAF = ("X", ())


@lru_cache(None)
def shapes(n):
    if n == 1:
        return {LEAF}
    result = set()
    for left_size in range(1, n):
        for left in shapes(left_size):
            for right in shapes(n - left_size):
                for kind in ("S", "P"):
                    children = []
                    for tree in (left, right):
                        children.extend(tree[1] if tree[0] == kind else [tree])
                    if kind == "P":
                        children.sort()
                    result.add((kind, tuple(children)))
    return result


def ancestors(tree):
    before = []

    def visit(t, earlier):
        if t == LEAF:
            before.append(earlier)
            return 1 << (len(before) - 1)
        used = 0
        for child in t[1]:
            used |= visit(child, earlier | used if t[0] == "S" else earlier)
        return used

    visit(tree, 0)
    return before


def ranks(before):
    n = len(before)
    full = (1 << n) - 1
    counts = [[0] * n for _ in range(n)]
    ways = {0: 1}
    edges = {}
    # Count valid prefixes that reach each ideal.
    for mask in range(full):
        if mask not in ways:
            continue
        edges[mask] = []
        for x, needed in enumerate(before):
            if (mask >> x) & 1 or needed & ~mask:
                continue
            after = mask | (1 << x)
            ways[after] = ways.get(after, 0) + ways[mask]
            edges[mask].append((x, after))
    # Count suffixes and multiply prefix and suffix counts at each transition.
    tails = {full: 1}
    for mask in reversed(edges):
        tails[mask] = sum(tails[after] for _, after in edges[mask])
        for x, after in edges[mask]:
            counts[x][mask.bit_count()] += ways[mask] * tails[after]
    assert all(sum(row) == ways[full] for row in counts)
    return counts, ways[full]


def merge_count(n, r, s):
    # With one-based r and s, the second list wins if the first r+s-1
    # entries contain fewer than r elements from the first list.
    k = r + s - 1
    return sum(comb(k, i) * comb(2 * n - k, n - i) for i in range(r))


def check(n):
    weights = [[merge_count(n, i + 1, j + 1) for j in range(n)] for i in range(n)]
    minima = {"all": None, "parallel": None}
    pairs = 0
    for tree in shapes(n):
        before = ancestors(tree)
        counts, total = ranks(before)
        for y in range(n):
            covers = before[y]
            for z in range(n):
                if before[y] & (1 << z):
                    covers &= ~before[z]
            for x in range(n):
                if not covers & (1 << x):
                    continue
                pairs += 1
                top = sum(
                    cx * cy * weights[i][j]
                    for i, cx in enumerate(counts[x])
                    if cx
                    for j, cy in enumerate(counts[y])
                    if cy
                )
                q = Fraction(top, total**2 * comb(2 * n, n))
                for kind in (["all", "parallel"] if tree[0] == "P" else ["all"]):
                    bound = Fraction(1, 2 * (n + (kind == "all")))
                    assert q >= bound, (tree, x, y, q, bound)
                    if minima[kind] is None or q < minima[kind]:
                        minima[kind] = q
    print(n, len(shapes(n)), pairs, minima["all"], minima["parallel"] or "none")


if __name__ == "__main__":
    print("n shapes covers min_all min_parallel")
    for n in range(2, 9):
        check(n)
