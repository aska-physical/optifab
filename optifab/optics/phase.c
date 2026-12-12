#include "phase.h"

#include <math.h>
#include <stdlib.h>

enum { TERMS = 15 };
static const double pi = 0x1.921fb54442d18p+1;
static const double turn = 0x1.921fb54442d18p+2;

static double principal(double x)
{
    return x - turn * ceil((x - pi) / turn);
}

static void basis(double x, double y, double *b)
{
    const double xx = x*x, yy = y*y, xy = x*y;
    b[0] = 1;
    b[1] = x;     b[2] = y;
    b[3] = xx;    b[4] = xy;    b[5] = yy;
    b[6] = xx*x;  b[7] = xx*y;  b[8] = x*yy;  b[9] = yy*y;
    b[10] = xx*xx; b[11] = xx*xy; b[12] = xx*yy; b[13] = xy*yy; b[14] = yy*yy;
}

static double evaluate(const double *b, const double *c)
{
    double value = 0;
    for (int i = 0; i < TERMS; ++i)
        value += b[i]*c[i];
    return value;
}

typedef struct {
    double lhs[TERMS][TERMS], rhs[TERMS];
} normal;

static void add_row(normal *fit, const double *b, double residual, double weight)
{
    for (int i = 0; i < TERMS; ++i) {
        if (b[i] == 0)
            continue;
        double a = weight*b[i];
        fit->rhs[i] += a*residual;
        for (int j = 0; j <= i; ++j)
            fit->lhs[i][j] += a*b[j];
    }
}

/* Cholesky on normalised coordinates, omitting the unobservable piston for
 * the chord fit. Reject small pivots instead of filling holes via a ridge. */
static int correct(normal *fit, int first, double *c)
{
    double (*a)[TERMS] = fit->lhs, *d = fit->rhs;
    double scale = 0;
    for (int i = first; i < TERMS; ++i)
        scale = fmax(scale, a[i][i]);
    for (int i = first; i < TERMS; ++i) {
        for (int j = first; j <= i; ++j) {
            double v = a[i][j];
            for (int k = first; k < j; ++k)
                v -= a[i][k]*a[j][k];
            if (i == j) {
                if (!(v > scale*1e-12))
                    return 0;
                a[i][i] = sqrt(v);
            } else {
                a[i][j] = v/a[j][j];
                d[i] -= a[i][j]*d[j];
            }
        }
        d[i] /= a[i][i];
    }
    for (int i = TERMS-1; i >= first; --i) {
        for (int j = i+1; j < TERMS; ++j)
            d[i] -= a[j][i]*d[j];
        d[i] /= a[i][i];
        c[i] += d[i];
    }
    return 1;
}

/* Centre a small parallel-chord stencil on the measured slope. Compute a
 * median in that local lift so a cluster straddling +/-pi stays together. */
static double median_offset(const double *edges, size_t h, size_t w,
                            size_t row, size_t col)
{
    double offsets[9], centre = edges[row*w+col];
    int count = 0;
    for (size_t i = row-(row > 0); i <= row+1 && i < h; ++i) {
        for (size_t j = col-(col > 0); j <= col+1 && j < w; ++j) {
            if (isnan(edges[i*w+j]))
                continue;
            double d = principal(edges[i*w+j] - centre);
            int k = count++;
            while (k && offsets[k-1] > d) {
                offsets[k] = offsets[k-1];
                --k;
            }
            offsets[k] = d;
        }
    }
    return (offsets[(count-1)/2]+offsets[count/2])/2;
}

static double weight(double residual, double width)
{
    double r = residual/width;
    double q = 1/(1+r*r);
    return q*q;
}

/* The same coefficients generate both slope fields, hence zero discrete curl.
 * Start with local jets then shrink a circular robust loss on the original
 * chords. A slope crossing the principal cut can change lifts between passes. */
static int slopes(const double *edges, size_t h, size_t w, double *c, int restart)
{
    static const double widths[] = {0.35, 0.5, 0.35, 0.25, 0.08, 0.025, 0.008};
    double dx = 2.0/(w-1), dy = 2.0/(h-1);
    for (size_t pass = restart; pass < sizeof widths / sizeof *widths; ++pass) {
        normal fit = {0};
        for (size_t row = 0; row < h; ++row) {
            double y = row*dy-1;
            for (size_t col = 0; col < w; ++col) {
                double x = col*dx-1, b[TERMS];
                /* Grow from the centre, where radial aberrations often vary
                 * slowly. The curvature restart uses the whole aperture. */
                if (!restart && h >= 12 && w >= 12 && pass < 3 &&
                    x*x+y*y > 0.36+0.20*pass)
                    continue;
                basis(x, y, b);
                for (int vertical = 0; vertical < 2; ++vertical) {
                    const double *e = edges + vertical*h*w;
                    double observed = e[row*w+col];
                    if (isnan(observed))
                        continue;
                    double chord[TERMS];
                    basis(vertical ? x : x+dx, vertical ? y+dy : y, chord);
                    for (int k = 0; k < TERMS; ++k)
                        chord[k] -= b[k];
                    double residual = principal(observed - evaluate(chord, c));
                    double penalty = residual;
                    if (pass == 0) {
                        penalty = median_offset(e, h, w, row, col);
                        residual = principal(observed + penalty);
                    }
                    add_row(&fit, chord, residual, weight(penalty, widths[pass]));
                }
            }
        }
        if (!correct(&fit, 1, c))
            return 0;
    }
    return 1;
}

/* A second difference can be unaliased even when many first differences
 * cross the cut. Fit the three entries of the discrete Hessian jointly,
 * leaving the affine part to the subsequent chord and phase projections. */
static int curvatures(const double *edges, size_t h, size_t w, double *c)
{
    static const double widths[] = {0.8, 0.4, 0.2, 0.08, 0.03, 0.01};
    double dx = 2.0/(w-1), dy = 2.0/(h-1);
    for (size_t pass = 0; pass < sizeof widths / sizeof *widths; ++pass) {
        normal fit = {0};
        for (size_t i = 0; i < h*w; ++i) {
            double x = (i%w)*dx-1, y = (i/w)*dy-1;
            for (int axis = 0; axis < 2; ++axis) {
                const double *e = edges + axis*h*w;
                if (isnan(e[i]))
                    continue;
                for (int other = axis; other < 2; ++other) {
                    size_t j = i + (other ? w : 1);
                    if (j >= h*w || isnan(e[j]))
                        continue;
                    double a[TERMS], b[TERMS], d[TERMS], f[TERMS];
                    double ax = axis ? 0 : dx, ay = axis ? dy : 0;
                    double bx = other ? 0 : dx, by = other ? dy : 0;
                    basis(x, y, a);
                    basis(x+ax, y+ay, b);
                    basis(x+bx, y+by, d);
                    basis(x+ax+bx, y+ay+by, f);
                    for (int k = 3; k < TERMS; ++k)
                        a[k] += f[k]-b[k]-d[k];
                    a[0] = a[1] = a[2] = 0;
                    /* A half-turn spike on every even-even pixel aliases
                     * as pi*(row+1)*(col+1). For the mixed term only,
                     * favour the small-curvature lift in (-pi/2, pi/2].
                     * This is a sampling prior on the restart. */
                    double difference = e[j] - e[i] - evaluate(a, c);
                    double r = axis == other ? principal(difference)
                                              : 0.5*principal(2*difference);
                    add_row(&fit, a, r, weight(r, widths[pass]));
                }
            }
        }
        if (!correct(&fit, 3, c))
            return 0;
    }
    return 1;
}

/* Anchor the global turn by the circular mean, then peel outliers and refit
 * the lifted samples. Each accepted datum has exactly one lift within tol. */
static size_t project(const double *values, size_t h, size_t w, double tol, double *c)
{
    static const double widths[] = {0.6, 0.15, 0.03, 0.003};
    const int passes = (int)(sizeof widths / sizeof *widths);
    double dx = 2.0/(w-1), dy = 2.0/(h-1);
    for (int pass = -1; pass <= passes; ++pass) {
        normal fit = {0};
        double sine = 0, cosine = 0;
        for (size_t row = 0; row < h; ++row) {
            for (size_t col = 0; col < w; ++col) {
                double value = values[row*w+col];
                if (isnan(value))
                    continue;
                double b[TERMS];
                basis(col*dx-1, row*dy-1, b);
                double d = principal(value - evaluate(b, c));
                if (pass < 0) {
                    sine += sin(d);
                    cosine += cos(d);
                } else if (pass < passes) {
                    add_row(&fit, b, d, weight(d, fmax(widths[pass], tol)));
                } else if (fabs(d) <= tol) {
                    add_row(&fit, b, d, 1);
                }
            }
        }
        if (pass < 0)
            c[0] = atan2(sine, cosine);
        else if (!correct(&fit, 0, c))
            break;
    }
    c[0] = principal(c[0]);
    size_t support = 0;
    for (size_t i = 0; i < h*w; ++i) {
        double b[TERMS];
        basis((i%w)*dx-1, (i/w)*dy-1, b);
        if (fabs(principal(values[i]-evaluate(b, c))) <= tol)
            ++support;
    }
    return support;
}

int of_unwrap(size_t h, size_t w, const double *wrapped, const uint8_t *aperture,
              double tol, double *phase, int32_t *wraps, uint8_t *outlier)
{
    if (!wrapped || !phase || !wraps || !outlier || !(tol > 0 && tol < pi)
        || h < 5 || w < 5 || h > SIZE_MAX/(2*sizeof(double))/w)
        return OF_PHASE_INVALID;
    size_t n = h*w, active = 0, good = 0;
    for (size_t i = 0; i < n; ++i) {
        int inside = !aperture || aperture[i];
        if (inside && fabs(wrapped[i]) > pi)
            return OF_PHASE_INVALID;
        phase[i] = inside ? wrapped[i] : NAN;
        active += inside;
        outlier[i] = 0;
    }

    /* An exactly constant 2x2 tile may be a saturated detector patch.
     * If these tiles are a minority, withhold them from fitting only.
     * Test their original readings against the recovered field below. */
    size_t flat = 0;
    for (size_t i = 0; i < n-w; ++i)
        if (i%w != w-1 && phase[i] == phase[i+1] && phase[i] == phase[i+w]
            && phase[i] == phase[i+w+1])
            outlier[i] = outlier[i+1] = outlier[i+w] = outlier[i+w+1] = 1;
    for (size_t i = 0; i < n; ++i)
        flat += outlier[i];
    if (flat < active/2)
        for (size_t i = 0; i < n; ++i)
            if (outlier[i])
                phase[i] = NAN;

    double *edges = malloc(2*n*sizeof *edges);
    if (!edges)
        return OF_PHASE_MEMORY;
    for (size_t i = 0; i < n; ++i) {
        edges[i] = i%w == w-1 ? NAN : principal(phase[i+1]-phase[i]);
        edges[n+i] = i >= n-w ? NAN : principal(phase[i+w]-phase[i]);
    }
    double c[TERMS] = {0};
    int ok = slopes(edges, h, w, c, 0);
    size_t support = ok ? project(phase, h, w, tol, c) : 0;
    /* Allow up to one quarter of the pupil, rounded to whole pixels.
     * A bare majority can accept a coherent but incorrect phase lift. */
    size_t required = active - (active+2)/4;
    if (!ok || support < required) {
        double alternative[TERMS] = {0};
        if (curvatures(edges, h, w, alternative) &&
            slopes(edges, h, w, alternative, 1)) {
            size_t count = project(phase, h, w, tol, alternative);
            if (!ok || count > support)
                for (int k = 0; k < TERMS; ++k)
                    c[k] = alternative[k];
            ok = 1;
        }
    }
    free(edges);
    if (!ok)
        return OF_PHASE_RANK;

    double dx = 2.0/(w-1), dy = 2.0/(h-1);
    for (size_t i = 0; i < n; ++i) {
        wraps[i] = 0;
        outlier[i] = 0;
        if (aperture && !aperture[i])
            continue;
        double b[TERMS];
        basis((i%w)*dx-1, (i/w)*dy-1, b);
        double p = evaluate(b, c);
        double d = p-wrapped[i];
        outlier[i] = isnan(d) || fabs(principal(d)) > tol;
        good += !outlier[i];
        double z = outlier[i] ? ceil((p-pi)/turn) : round(d/turn);
        if (!(z >= INT32_MIN && z <= INT32_MAX))
            return OF_PHASE_RANK;
        wraps[i] = (int32_t)z;
        phase[i] = p;
    }
    return good >= required ? OF_PHASE_OK : OF_PHASE_NO_CONSENSUS;
}
