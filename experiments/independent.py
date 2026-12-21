"""Check the finite extremum and the reduction to min-sum set cover.

The code uses only the Python standard library. Every distance in the
enumeration is an integer. A row test consumes a target if it reaches it.
"""

from fractions import Fraction
from itertools import permutations, product
from math import acos, factorial, pi, sqrt
from random import Random


def scan(a, b, d):
    count = threshold = 0
    for i in a:
        nearest = None
        for j in b:
            count += 1
            v = d[i][j]
            if v < threshold:
                break
            if nearest is None or v < nearest:
                nearest = v
        else:
            threshold = nearest
    return threshold, count


def opt_cover(d):
    n = len(d)
    h = max(map(min, d))
    masks = [sum(1 << i for i in range(n) if d[i][j] < h) for j in range(n)]
    # The Bellman state is the set of used columns.
    cost = [0] * (1 << n)
    for s in reversed(range((1 << n) - 1)):
        union = 0
        for j in range(n):
            if (1 << j) & s:
                union |= masks[j]
        cost[s] = (
            n
            - union.bit_count()
            + min(cost[s | (1 << j)] for j in range(n) if not (1 << j) & s)
        )
    return cost[0]


def enumerate_orders(d):
    n = len(d)
    p = list(permutations(range(n)))
    h = max(map(min, d))
    best = n * n
    total = 0
    for a, b in product(p, repeat=2):
        value, cost = scan(a, b, d)
        assert value == h
        total += cost
        best = min(best, cost)
    assert opt_cover(d) == best
    return best, Fraction(total, len(p) ** 2)


def main():
    rng = Random(12345)
    print("n  order pairs  optimum  mean on the line")
    for n in range(1, 7):
        m = 2 * n + 1
        line = [[abs(m * i - (m + 1) * j - 1) for j in range(n)] for i in range(n)]
        assert len({v for row in line for v in row}) == n * n
        best, avg = enumerate_orders(line)
        expected = Fraction(n * (n + 1), 2) + Fraction(n - 1, 2) * sum(
            Fraction(1, i + 1) for i in range(n)
        )
        assert best == n * (n + 1) // 2 and avg == expected
        equal = [[abs(4 * i - 4 * j - 1) for j in range(n)] for i in range(n)]
        assert enumerate_orders(equal) == (n * n, n * n)
        print(n, factorial(n) ** 2, best, avg)
    samples = 300
    for _ in range(samples):
        n = 4
        x = list(range(n * n))
        rng.shuffle(x)
        d = [x[i * n : (i + 1) * n] for i in range(n)]
        assert enumerate_orders(d)[1] <= Fraction(n * (n + 1), 2) + Fraction(
            n - 1, 2
        ) * Fraction(25, 12)
        enumerate_orders([[a % 4 for a in row] for row in d])
    print(f"{2 * samples} extra {n}x{n} matrices verified, including ties")
    s = 1.9
    p = 2 * pi / (sqrt(3) * s * s)
    b = (2 * acos(s / 2) - (s / 2) * sqrt(4 - s * s)) / pi
    ub = (
        p * p / 18 * (1 + 3 * (1 - 3 * b) + 5 * (1 - 6 * b))
        + (1 - p * (1 - 3 * b)) * 1.5 * p
    )
    lb = 5 * pi / (18 * sqrt(3))
    assert 0.5038 < lb < ub < 0.529
    print("Planar constant bounds", lb, ub)


if __name__ == "__main__":
    main()
