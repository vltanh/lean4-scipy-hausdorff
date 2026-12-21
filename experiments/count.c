/* Independent instrumented early-break scan in already-permuted order.
   Empty inputs, nonfinite entries and overflow are outside this experiment. */
#include <math.h>
#include <stdint.h>

uint64_t count_pairs(int64_t n, int64_t dim, const double *x, const double *y,
                     double *value, int64_t *pair) {
    uint64_t work = 0;
    double threshold = 0;
    for (int64_t i = 0; i < n; ++i) {
        double best = INFINITY;
        int64_t witness = -1, j = 0;
        for (; j < n; ++j) {
            double dist = 0;
            for (int64_t k = 0; k < dim; ++k) {
                const double delta = x[dim * i + k] - y[dim * j + k];
                dist += delta * delta;
            }
            ++work;
            if (dist < threshold)
                break;
            if (dist < best) {
                best = dist;
                witness = j;
            }
        }
        if (j == n) {
            threshold = best;
            pair[0] = i;
            pair[1] = witness;
        }
    }
    *value = sqrt(threshold);
    return work;
}
