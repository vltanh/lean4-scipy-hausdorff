"""Count checks on saved runs without replaying a sequential scan.

Use indexed radius searches to recover the earliest successful target rank
on each row. This validation is for unshifted clouds. For translated clouds,
a large fraction of all targets may be returned by a radius query.
"""

import csv
from pathlib import Path

import numpy as np
from scipy.spatial import cKDTree
from scipy.spatial.distance import directed_hausdorff


def ranks(n):
    rng = np.random.RandomState(0)
    ia, ib = rng.permutation(n), rng.permutation(n)
    # All targets tie on the unique farthest row, so we can check the first target.
    aa, bb = np.zeros((n, 1)), np.zeros((n, 1))
    aa[ia[0], 0] = 0.5
    aa[ia[-1], 0] = 1
    assert directed_hausdorff(aa, bb)[1:] == (ia[-1], ib[0])
    return ia, ib


def indexed_count(a, b, ia, ib):
    n = len(a)
    tree = cKDTree(b)
    distance = tree.query(a[ia])[0]
    threshold = np.r_[0.0, np.maximum.accumulate(distance[:-1])]
    rank = np.empty(n, np.int64)
    rank[ib] = np.arange(1, n + 1)
    work = 0
    for start in range(0, n, 8192):
        sl = slice(start, start + 8192)
        # Shrink the radius by one representable step to enforce strict <.
        radii = np.maximum(0.0, np.nextafter(threshold[sl], -np.inf))
        hits = tree.query_ball_point(a[ia[sl]], radii, return_sorted=False)
        work += sum(min((int(rank[j]) for j in row), default=n) for row in hits)
    return work


def main():
    cache = {}
    for name in ["square", "cube"]:
        with Path(__file__).with_name(name + ".csv").open() as source:
            results = list(csv.DictReader(source))
        for row in results:
            n, d, rep = map(int, (row["n"], row["d"], row["rep"]))
            if n not in cache:
                # Use a tie check with positive threshold from the start.
                ia, ib = ranks(n)
                cache[n] = (ia, ib)
            a, b = np.random.default_rng([2026, n, d, rep]).random((2, n, d))
            check = indexed_count(a, b, *cache[n])
            assert check == int(row["pairs"]), (row, check)
        print(name, len(results), "counts verified via radius search")


if __name__ == "__main__":
    main()
