"""Independent finite checks of the scan, row formula and planar construction."""

import ctypes as ct
import tempfile
from itertools import permutations
from math import factorial

import numpy as np
from reproduce import make_counter, run
from scipy.spatial.distance import cdist


def rings(m):
    eps = 1 / (1000 * m * m)
    step = eps / m
    rng = np.random.default_rng(17 * m)

    def circle(n, rad):
        angle = np.pi * np.arange(1, n + 1) / m
        return rad[:, None] * np.column_stack((np.cos(angle), np.sin(angle)))

    r = 0.25 + step * np.arange(1, 2 * m + 1)
    a = circle(2 * m, r)
    outer = circle(m, r[:m] + 1 - rng.uniform(eps, 2 * eps, m))
    central = rng.uniform(-step / 20, step / 20, (m, 2))
    return np.vstack([a, [4.0, 0.0]]), np.vstack([outer, central, [5.0, 0.0]])


def direct(matrix):
    h = 0.0
    work = 0
    for row in matrix:
        first = np.flatnonzero(row < h)
        work += int(first[0] + 1) if len(first) else len(row)
        h = max(h, row.min())
    return h, work


def exact_sum(matrix):
    # For a fixed row order, sum over all column orders without listing them.
    n = len(matrix)
    h = 0.0
    total = 0
    for row in matrix:
        k = int((row < h).sum())
        total += factorial(n) * (n + 1) // (k + 1) if k else factorial(n) * n
        h = max(h, row.min())
    return total


def audit(fn, a, b):
    n = len(a)
    mat = cdist(a, b, metric="sqeuclidean")
    orders = [np.array(s) for s in permutations(range(n))]
    best = n * n
    total = 0
    for pi in orders:
        subtotal = 0
        for sigma in orders:
            test = mat[pi][:, sigma]
            h2, work = direct(test)
            result = ct.c_double()
            ij = np.empty(2, np.int64)
            assert fn(*a.shape, a[pi], b[sigma], ct.byref(result), ij) == work
            assert np.isclose(result.value, np.sqrt(h2), atol=1.0e-14, rtol=1.0e-14)
            assert test[tuple(ij)] == h2
            best = min(best, work)
            subtotal += work
        assert subtotal == exact_sum(mat[pi])
        total += subtotal
    print(n, len(orders) ** 2, best, total / len(orders) ** 2)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        fn = make_counter(tmp)
        a, b = rings(2)
        print("size, permutation pairs, minimum, average")
        audit(fn, a, b)
        audit(fn, b, a)
        audit(fn, a, a)  # ties, strict inequality, no intersection deletion
        print("m, forward work, reverse work, reverse lower bound")
        for m in [4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]:
            a, b = rings(m)
            # Stream the geometry check for the m outer points.
            for i in range(0, m, 128):
                close = cdist(b[i : min(i + 128, m)], a) < 1
                assert np.all(close.sum(axis=1) == 1)
                assert np.array_equal(
                    close.argmax(axis=1), np.arange(i, min(i + 128, m))
                )
            last_max = -np.inf
            for i in range(0, 2 * m, 128):
                hub = cdist(a[i : min(i + 128, 2 * m)], b[m : 2 * m])
                assert hub.max() < 0.3
                assert np.all(hub.max(axis=1)[:-1] < hub.min(axis=1)[1:])
                assert last_max < hub[0].min()
                last_max = hub[-1].max()
            fw = run(fn, a, b)
            bw = run(fn, b, a)
            assert fw[1] == bw[1] == 1.0
            assert bw[0] >= m * (m + 1) // 2
            print(m, fw[0], bw[0], m * (m + 1) // 2)


if __name__ == "__main__":
    main()
