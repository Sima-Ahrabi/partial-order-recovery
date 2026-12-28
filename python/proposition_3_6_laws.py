"""Section 3.5: the set of tasks after the chain has the same law under uniform sampling and random priorities.

Every valid extension is counted once for uniform sampling. For random priorities, the rankings that produce each
extension are counted. The laws of the full sequences are compared as well.
Usage: python3 proposition_3_6_laws.py
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial


def outcomes(k, m, required):
    # Tasks are numbered 0,...,k-1 for the chain and k,...,k+m-1 for extras.
    n = k + m
    predecessors = [0] * n
    for i in range(1, k):
        predecessors[i] = 1 << (i - 1)
    predecessors[k - 1] |= required << k

    def available(done):
        return [i for i in range(n) if not done & (1 << i) and predecessors[i] & ~done == 0]

    def extensions(done, prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for i in available(done):
                yield from extensions(done | (1 << i), prefix + (i,))

    linear = Counter(extensions(0, ()))
    assert all(v == 1 for v in linear.values())
    ranked = Counter()
    # Highest priority first. Cache availability by the set of completed tasks.
    ready = {d: set(available(d)) for d in range(1 << n)}
    for ranking in permutations(range(n)):
        done = 0
        order = []
        for _ in range(n):
            task = next(i for i in ranking if i in ready[done])
            order.append(task)
            done |= 1 << task
        ranked[tuple(order)] += 1
    assert ranked.total() == factorial(n)
    assert linear.keys() == ranked.keys()
    return linear, ranked


def witnesses(counts, k):
    masses = Counter()
    for seq, count in counts.items():
        tail = frozenset(seq[seq.index(k - 1) + 1 :])
        masses[tail] += count
    return {tail: Fraction(count, counts.total()) for tail, count in masses.items()}


def main():
    for n in range(4, 9):
        m = n // 2
        k = n - m
        different = 0
        for required in range(1 << m):
            u, p = outcomes(k, m, required)
            sets = witnesses(u, k)
            assert sets == witnesses(p, k)
            # For a specified subset of size j, exactly those j free tasks
            # occur after the last task of D. Its probability is
            # r * integral_0^1 w^(n-j-1) (1-w)^j dw = r/((n-j)*C(n,j)).
            r = k + required.bit_count()
            assert len(sets) == 1 << (n - r)
            for tail, mass in sets.items():
                j = len(tail)
                assert mass == Fraction(r, (n - j) * comb(n, j))
            if any(u[s] * p.total() != p[s] * u.total() for s in u):
                different += 1
            if (n, required) == (4, 0):

                def first(law):
                    return Fraction(sum(v for s, v in law.items() if s[0] == 0), law.total())

                print("n=4, empty S, probability c1 is first:", first(u), first(p))
        print(f"n={n} matched set laws {1<<m}/{1<<m}, different full laws {different}/{1<<m}")


if __name__ == "__main__":
    main()
