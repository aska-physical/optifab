#include "phase.h"

#include <math.h>
#include <stdio.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "phase line %d failed: %s\n", __LINE__, #expr); \
    return 1; \
} } while (0)

int main(void)
{
    enum { H = 64, W = 72, N = H*W };
    const double turn = 2*acos(-1.0), tol = 1e-7;
    double raw[N] = {0}, fit[N], truth[N];
    int32_t counts[N];
    uint8_t mask[N] = {0}, rejected[N], faulty[N];

    CHECK(of_unwrap(H, W, NULL, mask, tol, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(4, W, raw, mask, tol, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(SIZE_MAX, W, raw, mask, tol, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(H, W, raw, mask, NAN, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(H, W, raw, mask, 0, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(H, W, raw, mask, turn/2, fit, counts, rejected) == OF_PHASE_INVALID);
    CHECK(of_unwrap(H, W, raw, mask, tol, fit, counts, rejected) == OF_PHASE_RANK);
    CHECK(of_unwrap(H, W, raw, NULL, tol, fit, counts, rejected) == OF_PHASE_OK);
    raw[0] = INFINITY;
    CHECK(of_unwrap(H, W, raw, NULL, tol, fit, counts, rejected) == OF_PHASE_INVALID);
    raw[0] = -4;
    CHECK(of_unwrap(H, W, raw, NULL, tol, fit, counts, rejected) == OF_PHASE_INVALID);

    /* Primary spherical aberration and tilt. Exercise a central saturated
     * patch, distributed spikes and missing values, then an annular pupil
     * with no central chords and steep gradients at the outer rim.
     * The last trial adds half turns on a quarter of the pupil. */
    for (int trial = 0; trial < 4; ++trial) {
        for (int i = 0; i < N; ++i) {
            double x = 2.0*(i%W)/(W-1)-1, y = 2.0*(i/W)/(H-1)-1;
            double r2 = x*x+y*y;
            mask[i] = r2 <= 1 && (trial != 2 || r2 > 0.45);
            truth[i] = 0.237 + 198*r2*(r2-1) + 1.3*x - 0.42*y;
            raw[i] = mask[i] ? remainder(truth[i], turn) : INFINITY;
            faulty[i] = 0;
            if (trial == 0 && fabs(x) < 0.41 && fabs(y) < 0.41) {
                raw[i] = 0;
                faulty[i] = 1;
            }
            if (trial == 1 && mask[i] && (i%W + i/W)%4 == 0) {
                raw[i] = (i%2) ? NAN : remainder(raw[i]+2.4, turn);
                faulty[i] = 1;
            }
            if (trial == 3 && mask[i] && (i%W)%2 == 0 && (i/W)%2 == 0) {
                raw[i] = remainder(raw[i] + turn/2, turn);
                faulty[i] = 1;
            }
        }
        CHECK(of_unwrap(H, W, raw, mask, tol, fit, counts, rejected) == OF_PHASE_OK);
        for (int i = 0; i < N; ++i) {
            CHECK(rejected[i] == faulty[i]);
            if (mask[i]) {
                CHECK(fabs(fit[i]-truth[i]) < 1e-10);
                CHECK(counts[i] == lround(truth[i]/turn));
            } else {
                CHECK(isnan(fit[i]) && counts[i] == 0);
            }
        }
    }

    /* A scrambled pupil must fail closed even if its gradient fit has rank. */
    uint32_t seed = 17;
    for (int i = 0; i < N; ++i) {
        seed = 1664525u*seed + 1013904223u;
        raw[i] = turn*((double)seed/UINT32_MAX - 0.5);
    }
    CHECK(of_unwrap(H, W, raw, NULL, tol, fit, counts, rejected) == OF_PHASE_NO_CONSENSUS);
    for (int i = 0; i < N; ++i)
        CHECK(isfinite(fit[i]));
    return 0;
}
