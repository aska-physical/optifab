/* Real 3x3 Bloch blocks for a supported lattice with one joint per cell. */
#include <math.h>
#include <stddef.h>

enum { OK, NON_POSITIVE, INVALID };

/* LDL^T without pivoting. A nonpositive pivot suffices to reject a block.
 * On success, use triangular solves to form its symmetric inverse. */
static int factor(const double *k, double *h, double *logdet)
{
    const double d0 = k[0];
    if (d0 <= 0) return NON_POSITIVE;
    const double l10 = k[3] / d0, l20 = k[6] / d0;
    const double d1 = k[4] - l10 * k[3];
    if (d1 <= 0) return NON_POSITIVE;
    const double s = k[7] - l10 * k[6];
    const double l21 = s / d1;
    const double d2 = k[8] - l20 * k[6] - l21 * s;
    if (d2 <= 0) return NON_POSITIVE;

    *logdet += log(d0) + log(d1) + log(d2);
    h[8] = 1 / d2;
    h[7] = h[5] = -l21 * h[8];
    h[4] = 1 / d1 - l21 * h[5];
    h[6] = h[2] = -l10 * h[5] - l20 * h[8];
    h[3] = h[1] = -l10 * h[4] - l20 * h[7];
    h[0] = 1 / d0 - l10 * h[1] - l20 * h[2];
    return OK;
}

/* Supply theta[6], blocks[n^3][3][3] and exactly one of
 *   geometric[n^3][3][3] for assembly (blocks holds the material part)
 *   result[7] for evaluation (combined blocks, negative mean logdet and gradient).
 * Ignore all outputs on failure. The third grid index varies fastest. */
int lattice(int n, const double *theta, double b, double c, double b0,
            double *blocks, double *geometric, double *result)
{
    if ((n != 1 && n != 2 && n != 4) || !theta || !blocks ||
        ((result == NULL) == (geometric == NULL)) || !isfinite(b) || !isfinite(c) ||
        !isfinite(b0) || b <= 0 || c <= 0 || b0 <= 0) return INVALID;
    for (int i = 0; i < 6; ++i)
        if (!isfinite(theta[i]) || (i < 3 && theta[i] <= 0)) return INVALID;

    const int count = n * n * n;
    const double *t = theta + 3;
    static const double weight[] = {0, 2, 4, 2};  /* 2 - 2 cos(m pi/2) */
    double sums[7] = {0};
    for (int m = 0; m < count; ++m) {
        const int q = 4 / n;
        const int x = q * (m / (n * n)), y = q * (m / n % n), z = q * (m % n);
        const double body = b0 * weight[(x+y+z) % 4] / 3;
        const double w[] = {weight[(y+z) % 4], weight[(z+x) % 4], weight[(x+y) % 4]};
        double *k = blocks + 9*m;
        double g[9];
        for (int i = 0; i < 3; ++i) {
            /* Link i has projector (e_j+e_r)(e_j+e_r)^T/2. */
            const int j = (i+1) % 3, r = (i+2) % 3;
            k[4*i] = theta[i] + body + b * (w[j] + w[r]) / 2;
            k[3*j+r] = k[3*r+j] = body + b * w[i] / 2;
            g[4*i] = t[j] + t[r] - c * (w[i]*t[i] + (w[j]*t[j] + w[r]*t[r]) / 2);
            g[3*j+r] = g[3*r+j] = c * w[i] * t[i] / 2;
        }
        for (int i = 0; i < 9; ++i) {
            if (!isfinite(g[i])) return INVALID;
            if (geometric) geometric[9*m+i] = g[i];
            else k[i] += g[i];
            if (!isfinite(k[i])) return INVALID;
        }
        if (geometric) continue;

        double h[9];
        const int status = factor(k, h, sums);
        if (status != OK) return status;
        /* d log det K = tr(K^{-1} dK), contracted with each bar derivative. */
        for (int i = 0; i < 3; ++i) {
            const int j = (i+1) % 3, r = (i+2) % 3;
            const double transverse = h[4*j] + h[4*r];
            sums[1+i] += h[4*i];
            sums[4+i] += transverse - c * w[i] * (h[4*i] + transverse / 2 - h[3*j+r]);
        }
    }
    if (result) {
        for (int i = 0; i < 7; ++i) {
            if (!isfinite(sums[i])) return INVALID;
            result[i] = -sums[i] / count;
        }
    }
    return OK;
}
