/* Time stepping for u_tt = c^2 (Laplacian u + source) with a PML.
 *
 * Arrays are (nx+4) x (ny+4) doubles, row-major, with two ghost layers that stay
 * zero.  s = (c dt / h)^2 per cell.  scheme: 0 = five-point leapfrog,
 * 1 = nine-point leapfrog, 2 = nine-point with modified-equation correction,
 *     u+ - 2u + u- = s L9 [ w ],   w = u + (s - 1)/12 L9 u,
 * evaluated in one sweep with a rolling three-row buffer for w.
 *
 * PML.  With sx = 1 + zx/p, sy = 1 + zy/p (p = d/dt) the layer solves
 *     (p + zx)(p + zy) u = c^2 { dx(sy/sx dx w) + dy(sx/sy dy w) + dx(1/sx dx r)/6 },
 *     r = dy(1/sy dy w).
 * The last term is the stretched nine-point cross difference.  Memory variables:
 * px on x-faces, py and qy on y-faces.  The product zx zy u is averaged over three
 * time levels, (u+ + 2u + u-)/4; evaluated at the middle level only, the corners
 * are unstable near the time-step limit.
 */
#include <stdlib.h>
#include <string.h>
#ifdef __SSE2__
#include <emmintrin.h>
#endif

#define NINE(a, b, c, j) ((4.0 * ((a)[j] + (c)[j] + (b)[(j) - 1] + (b)[(j) + 1]) \
    + (a)[(j) - 1] + (a)[(j) + 1] + (c)[(j) - 1] + (c)[(j) + 1] - 20.0 * (b)[j]) * (1.0 / 6.0))
#define FIVE(a, b, c, j) ((a)[j] + (c)[j] + (b)[(j) - 1] + (b)[(j) + 1] - 4.0 * (b)[j])

/* r = d_y (1/s_y) d_y w on columns [j0, j1) of one row; advances qy there.
 * Column j uses faces j-1/2 and j+1/2; face j0-1/2 must be undamped or a wall.
 * avg is scratch: the memory variable averaged to the current time level. */
static void cross_row(const double *restrict w, double *restrict r, double *restrict q,
                      double *restrict avg, const double *restrict zyf, long j0, long j1)
{
    avg[j0 - 1] = 0.0;
    for (long j = j0; j < j1; j++) {                 /* face j+1/2 has index j-1 */
        const double e = zyf[j - 1], old = q[j];
        q[j] = ((1.0 - 0.5 * e) * old - e * (w[j + 1] - w[j])) / (1.0 + 0.5 * e);
        avg[j] = 0.5 * (q[j] + old);
    }
    for (long j = j0; j < j1; j++)
        r[j] = w[j - 1] - 2.0 * w[j] + w[j + 1] + avg[j] - avg[j - 1];
}

int wave_run(long nx, long ny, long npml, long nsteps, int scheme,
             double *restrict u, double *restrict v, const double *restrict s,
             const double *zx, const double *zy,      /* dt * damping at cells  */
             const double *zxf, const double *zyf,    /* dt * damping at faces  */
             double *restrict px, double *restrict py, double *restrict qy,
             long nsrc, const long *src, const double *signal,
             long nrec, const long *rec, double *trace,
             const long *win, double *energy)
{
    const long N = ny + 4, M = (nx + 4) * N;
    double *buf = calloc((size_t)(3 * N), sizeof *buf);     /* rows of w */
    double *cross = calloc((size_t)(3 * N), sizeof *cross); /* rows of r */
    double *avg = calloc((size_t)N, sizeof *avg);
    if (!buf || !cross || !avg) { free(buf); free(cross); free(avg); return 1; }
#ifdef __SSE2__
    /* Ahead of a wavefront the field decays into subnormal numbers, which are
     * very slow; flush them to zero while stepping. */
    const unsigned mxcsr = _mm_getcsr();
    _mm_setcsr(mxcsr | 0x8040);
#endif
    for (long t = 0; t < nsteps; t++) {
        memset(cross, 0, (size_t)(3 * N) * sizeof *cross);
        if (scheme == 2) memset(buf, 0, (size_t)(3 * N) * sizeof *buf);
        for (long i = 0; i < nx + 2; i++) {
            /* Prepare row i+1 of w and r, then (from i = 2) update row i. */
            const double *wc = u + (i + 1) * N;
            if (scheme == 2 && i < nx + 2) {
                double *w = buf + ((i + 1) % 3) * N;
                if (i + 1 >= 1 && i + 1 <= nx + 2) {
                    const double *b = u + (i + 1) * N, *a = b - N, *c = b + N, *si = s + (i + 1) * N;
                    for (long j = 1; j < ny + 3; j++)
                        w[j] = b[j] + (si[j] - 1.0) * (1.0 / 12.0) * NINE(a, b, c, j);
                }
                wc = w;
            }
            const long in = i + 1 - 2;                      /* physical index of row i+1 */
            if (scheme && npml > 0 && in >= 0 && in < nx) {
                double *r = cross + ((i + 1) % 3) * N, *q = qy + (i + 1) * N;
                if (in <= npml || in >= nx - npml - 1) {
                    cross_row(wc, r, q, avg, zyf, 2, ny + 2);
                } else {
                    cross_row(wc, r, q, avg, zyf, 2, npml + 3);
                    cross_row(wc, r, q, avg, zyf, ny + 1 - npml, ny + 2);
                }
            } else {
                memset(cross + ((i + 1) % 3) * N, 0, (size_t)N * sizeof *cross);
            }
            if (i < 2) continue;

            const double *b = u + i * N, *si = s + i * N;
            const double *wa = scheme == 2 ? buf + ((i - 1) % 3) * N : b - N;
            const double *wb = scheme == 2 ? buf + (i % 3) * N : b;
            const double *ra = cross + ((i - 1) % 3) * N, *rb = cross + (i % 3) * N;
            const double *rc = cross + ((i + 1) % 3) * N;
            double *vi = v + i * N;
            const long ii = i - 2;
            const int frame = ii < npml || ii >= nx - npml;
            const long j0 = frame ? ny + 2 : npml + 2, j1 = frame ? ny + 2 : ny + 2 - npml;
            if (scheme == 0) {
                for (long j = j0; j < j1; j++) vi[j] = 2.0 * b[j] - vi[j] + si[j] * FIVE(wa, wb, wc, j);
            } else {
                for (long j = j0; j < j1; j++) vi[j] = 2.0 * b[j] - vi[j] + si[j] * NINE(wa, wb, wc, j);
            }
            /* PML cells of this row.  Plane 0 of px, py holds the newest memory
             * values and plane 1 the previous ones; their mean is at time t.
             * Faces i-1/2 were advanced with the previous row. */
            double *restrict x0 = px + i * N, *restrict x1 = px + M + i * N;
            double *restrict y0 = py + i * N, *restrict y1 = py + M + i * N;
            const double *xm0 = px + (i - 1) * N, *xm1 = px + M + (i - 1) * N;
            const double ex = zxf[ii + 1], zxi = zx[ii];
            for (int side = 0; side < 2; side++) {
                const long from = side ? j1 : 2, to = side ? ny + 2 : j0;
#pragma GCC ivdep
                for (long j = from; j < to; j++) {
                    const double ey = zyf[j - 1], zyj = zy[j - 2];
                    x1[j] = x0[j];
                    x0[j] = ((1.0 - 0.5 * ex) * x0[j] + (zyj - ex) * (wc[j] - wb[j])
                             - ex * (rc[j] - rb[j]) * (1.0 / 6.0)) / (1.0 + 0.5 * ex);
                    y1[j] = y0[j];
                    y0[j] = ((1.0 - 0.5 * ey) * y0[j] + (zxi - ey) * (wb[j + 1] - wb[j])) / (1.0 + 0.5 * ey);
                }
#pragma GCC ivdep
                for (long j = from; j < to; j++) {
                    const double div = 0.5 * (x0[j] + x1[j] - xm0[j] - xm1[j]
                                            + y0[j] + y1[j] - y0[j - 1] - y1[j - 1]);
                    const double lap = FIVE(wa, wb, wc, j) + (ra[j] - 2.0 * rb[j] + rc[j]) * (1.0 / 6.0);
                    const double z = 0.5 * (zxi + zy[j - 2]), q = 0.25 * zxi * zy[j - 2];
                    vi[j] = (2.0 * (1.0 - q) * b[j] - (1.0 - z + q) * vi[j]
                             + si[j] * (lap + div)) / (1.0 + z + q);
                }
            }
        }
        for (long m = 0; m < nsrc; m++) v[src[m]] += s[src[m]] * signal[t * nsrc + m];
        double *tmp = u; u = v; v = tmp;                 /* u is now step t+1 */
        for (long m = 0; m < nrec; m++) trace[t * nrec + m] = u[rec[m]];
        if (energy) {
            const long w = win[3] - win[2];
            for (long i = win[0]; i < win[1]; i++) {
                const double *b = u + (i + 2) * N + 2 + win[2];
                double *e = energy + (i - win[0]) * w;
                for (long j = 0; j < w; j++) e[j] += b[j] * b[j];
            }
        }
    }
#ifdef __SSE2__
    _mm_setcsr(mxcsr);
#endif
    free(buf); free(cross); free(avg);
    return 0;
}
