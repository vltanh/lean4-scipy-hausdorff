"""Check the limiting moments and finite square deviations."""

import math
import tempfile

import numpy as np
from reproduce import count, make_counter
from scipy.integrate import quad
from scipy.spatial import cKDTree


def variance_check():
    # Integrate the difference tail before averaging over time ratios.
    # This uses the original tail, without the antiderivative in the paper.
    def second(u):
        def integrand(y):
            v = (1 - u) * math.exp(-y)
            return 2 * y * v / (u + v)

        return quad(integrand, 0, np.inf, epsabs=2e-10)[0]

    def covariance(u):
        return math.pi**2 / 6 - (second(u) - math.log(u) ** 2) / 2

    answer, err = quad(covariance, 0, 1, epsabs=2e-9)
    assert abs(answer - 1) < 1e-7
    print(f"Nested quadrature variance {answer:.10f}, outer error estimate {err:.2g}")


def simulate_limit():
    # In (time, exp(-height)) coordinates the intensity is one. Process
    # increasing second coordinates, skipping points to the right of the
    # current leftmost time by sampling the next arrival at rate left.
    rng = np.random.default_rng(128945)
    reps = 250000
    output = np.zeros(reps)
    left, mark = np.ones(reps), np.zeros(reps)
    active = np.arange(reps)
    while len(active):
        old = left[active]
        mark[active] += rng.exponential(size=len(active)) / old
        new = old * rng.random(len(active))
        output[active] += (old - new) * np.log(mark[active])
        left[active] = new
        active = active[new > 1e-12]
    print(f"Poisson integral ({reps} runs, time cutoff 1e-12)")
    print(f"mean {output.mean():.6f}  sd {output.std(ddof=1):.6f}")
    print(f"theory {1 - np.euler_gamma:.6f}  1.000000")


def square():
    # Use the actual strict scan and a KD tree for the running radii.
    print("n reps   mean(Z)   sd(Z)   mean(proxy)   sd(proxy)   corr")
    with tempfile.TemporaryDirectory() as tmp:
        fn = make_counter(tmp)
        for n, reps in ((512, 2000), (2048, 1000), (8192, 300), (16384, 125)):
            order = np.arange(n)
            np.random.RandomState(0).shuffle(order)
            rng = np.random.default_rng([897143, n])
            z, proxy = [], []
            L = math.log(n)
            for _ in range(reps):
                a, b = rng.random((2, n, 2))
                cost, (h, _, _) = count(fn, a, b)
                distances = cKDTree(b).query(a)[0][order]
                assert math.isclose(distances.max(), h, rel_tol=1e-14)
                running = np.maximum.accumulate(np.r_[0.0, distances[:-1]])
                z.append(cost * (L / n) ** 2 - L)
                proxy.append(L - n * math.pi * np.mean(running**2))
            print(
                n,
                reps,
                *(
                    f"{v:.4f}"
                    for v in (
                        np.mean(z),
                        np.std(z, ddof=1),
                        np.mean(proxy),
                        np.std(proxy, ddof=1),
                        np.corrcoef(z, proxy)[0, 1],
                    )
                ),
                flush=True,
            )


if __name__ == "__main__":
    variance_check()
    simulate_limit()
    square()
