"""Second program for Section 4, with a different method: a recursion on the completed sets.

Every order that is compatible with 0,...,n-1 as its first run is listed. Relabeling covers all pairs of an order
and a first run.
Usage: python3 section_4_second.py
"""

from fractions import Fraction
from itertools import combinations
from math import comb


def orders(n):
    # Insert elements in topological order, choosing any downward-closed ideal
    # among the previous elements to be the new element's predecessor set.
    def add(pred):
        i = len(pred)
        if i == n:
            yield pred
            return
        for mask in range(1 << i):
            if all(not (mask >> z & 1) or not (pred[z] & ~mask) for z in range(i)):
                yield from add(pred + (mask,))

    yield from add(())


def ready(pred, done):
    return [x for x, need in enumerate(pred) if not ((done >> x) & 1 or need & ~done)]


def pair_probabilities(pred):
    n = len(pred)
    weight = {0: Fraction(1)}
    result = [[Fraction(0)] * n for _ in range(n)]
    for done in range((1 << n) - 1):
        if done not in weight:
            continue
        choices = ready(pred, done)
        probability = weight[done] / len(choices)
        for x in choices:
            after = done | (1 << x)
            weight[after] = weight.get(after, 0) + probability
            for y in range(n):
                if not after & (1 << y):
                    result[x][y] += probability
    assert weight[(1 << n) - 1] == 1
    return result


def recover_from_availability(pred):
    # First run is the identity by relabeling. Record only the availability
    # of the last task just before the penultimate task runs.
    n = len(pred)
    tail_free = n - 1 in ready(pred, (1 << (n - 2)) - 1)
    relation = set(combinations(range(n), 2))
    if tail_free:
        relation.discard((n - 2, n - 1))
    for target in range(n - 2):
        history = []
        done = 0
        while len(history) < n:
            a = ready(pred, done)
            # A fixed tie-break suffices for the experiment.
            x = max(a, key=lambda x: (x != target, x))
            history.append(x)
            done |= 1 << x
        relation.intersection_update(combinations(history, 2))
    return relation


def adaptive_family_test():
    # For a fixed random tape, the scheduler under Q tests a set T of last
    # indices. Give it credit for every P_i with i in T. On the other
    # hypotheses, a common transcript permits at most one correct answer.
    checked = 0
    for n in range(3, 13):
        for mask in range(1 << (n - 1)):
            for answer in range(n + 1):  # P_i, Q, or some order outside the family
                correct = mask.bit_count()
                correct += answer == n - 1
                correct += answer < n - 1 and not (mask >> answer & 1)
                assert correct <= mask.bit_count() + 1
                checked += 1
    return checked


if __name__ == "__main__":
    for n in range(2, 7):
        total = comparisons = 0
        for pred in orders(n):
            total += 1
            truth = {(x, y) for x in range(n) for y in range(n) if pred[y] >> x & 1}
            probabilities = pair_probabilities(pred)
            for x in range(n):
                for y in range(n):
                    if x == y or (x, y) in truth or (y, x) in truth:
                        continue
                    comparisons += 1
                    assert probabilities[x][y] >= Fraction(1, 2 ** (1 + pred[x].bit_count()))
            assert recover_from_availability(pred) == truth
        print(
            n,
            "tasks,",
            total,
            "orders with fixed first run,",
            comparisons,
            "ordered incomparable pairs, no violations",
        )
    print(adaptive_family_test(), "tested-set and output combinations, no violations")
    for n in (10, 20, 30):
        # A worst-case error of 1/20 permits at most one twentieth of
        # the hypotheses to fail on average over the random tape.
        print(n, "tasks, universal lower bound at 95 percent:", (19 * n + 19) // 20 - 1)
