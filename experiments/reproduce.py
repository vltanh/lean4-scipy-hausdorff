"""Default public SciPy call, an independent work counter, and a KD-tree check."""

import argparse
import csv
import ctypes as ct
import math
import platform
import subprocess
import tempfile
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy
from scipy.spatial import cKDTree
from scipy.spatial.distance import directed_hausdorff

HERE = Path(__file__).resolve().parent


def make_counter(tmp):
    binary = str(Path(tmp) / "scan.so")
    subprocess.run(
        [
            "cc",
            "-O3",
            "-std=c11",
            "-ffp-contract=off",
            "-fPIC",
            "-shared",
            str(HERE / "count.c"),
            "-o",
            binary,
            "-lm",
        ],
        check=True,
    )
    fn = ct.CDLL(binary).count_pairs
    buf = np.ctypeslib.ndpointer(np.float64, ndim=2, flags="C_CONTIGUOUS")
    fn.argtypes = [
        ct.c_int64,
        ct.c_int64,
        buf,
        buf,
        ct.POINTER(ct.c_double),
        np.ctypeslib.ndpointer(np.int64, ndim=1, flags="C_CONTIGUOUS"),
    ]
    fn.restype = ct.c_uint64
    return fn


def count(fn, a, b):
    assert a.shape == b.shape and len(a) > 0
    # With the rng argument omitted, SciPy 1.17 uses RandomState with seed 0.
    rng = np.random.RandomState(0)
    ia, ib = np.arange(len(a)), np.arange(len(b))
    rng.shuffle(ia)
    rng.shuffle(ib)
    out = ct.c_double()
    ij = np.empty(2, np.int64)
    work = fn(
        *a.shape,
        np.ascontiguousarray(a[ia]),
        np.ascontiguousarray(b[ib]),
        ct.byref(out),
        ij,
    )
    return work, (out.value, ia[ij[0]], ib[ij[1]])


def run(fn, a, b):
    start = perf_counter()
    actual = directed_hausdorff(a, b)
    ms = (perf_counter() - start) * 1000
    start = perf_counter()
    reference = cKDTree(b).query(a, k=1, eps=0)[0].max()
    kd_ms = (perf_counter() - start) * 1000
    work, measured = count(fn, a, b)
    assert measured[1:] == actual[1:], (actual, measured)
    assert math.isclose(measured[0], actual[0], rel_tol=1.0e-14)
    assert math.isclose(reference, actual[0], rel_tol=1.0e-14)
    return work, *actual, ms, kd_ms


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--sizes",
        type=int,
        nargs="+",
        default=[1000, 2000, 4000, 8000, 16000, 32000, 64000],
    )
    parser.add_argument("--reps", type=int, default=9)
    parser.add_argument("--dim", type=int, default=2)
    parser.add_argument(
        "--axes", type=int, default=1, help="last coordinates to translate"
    )
    parser.add_argument("--shift", type=float, default=0.0)
    parser.add_argument("--out", default="runs.csv")
    args = parser.parse_args()
    assert 1 <= args.axes <= args.dim and args.shift >= 0
    print(platform.python_version(), np.__version__, scipy.__version__)
    with tempfile.TemporaryDirectory() as tmp, open(args.out, "x", newline="") as out:
        fn = make_counter(tmp)
        write = csv.writer(out, lineterminator="\n")
        write.writerow(["n", "d", "rep", "pairs", "h", "i", "j", "scipy_ms", "tree_ms"])
        for n in args.sizes:
            sample = []
            for rep in range(args.reps):
                rng = np.random.default_rng([2026, n, args.dim, rep])
                a, b = rng.random((2, n, args.dim))
                if args.shift:
                    b[:, -args.axes :] += args.shift
                record = run(fn, a, b)
                write.writerow([n, args.dim, rep, *record])
                sample.append([record[0], record[-2], record[-1]])
            out.flush()
            work, ms, tree = np.median(sample, axis=0)
            d = args.dim
            if args.shift and args.axes == d:
                predicted = 2 * n * math.log(n)
            elif args.shift:
                ell = args.axes
                k = d - ell
                alpha = ell + k / 2
                distance = args.shift * math.sqrt(ell)
                q = (
                    (2 * math.pi * distance) ** (k / 2)
                    * ell ** (ell / 2)
                    / math.gamma(1 + alpha)
                )
                c = 2 ** (k - 1) / (2 * alpha)
                j = math.gamma(k / 2) * ell ** (ell / 2) / math.gamma(alpha)
                delta = (c * math.log(n) / (q * n)) ** (1 / alpha)
                predicted = n * j / q * delta ** (-k / 2)
            else:
                predicted = d * n * n / (2 ** (d - 1) * math.log(n))
            print(
                f"{n:7}  {int(work):11}  {work / predicted:.4f}  {ms:8.3f}  {tree:8.3f}",
                flush=True,
            )


if __name__ == "__main__":
    main()
