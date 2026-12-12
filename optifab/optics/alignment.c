#include "alignment.h"

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

static double dot(const double *a, const double *b)
{
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
}

/* The cross product also checks chirality. Positive comparisons reject NaNs. */
static int proper(const double *r, double tol)
{
    return fabs(dot(r, r) - 1) <= tol && fabs(dot(r+3, r+3) - 1) <= tol &&
           fabs(dot(r, r+3)) <= tol &&
           fabs(r[1]*r[5] - r[2]*r[4] - r[6]) <= tol &&
           fabs(r[2]*r[3] - r[0]*r[5] - r[7]) <= tol &&
           fabs(r[0]*r[4] - r[1]*r[3] - r[8]) <= tol;
}

/* Recover a homogeneous quaternion without dividing by a small scalar.
 * In a shifted chart the largest diagonal chooses the largest |q_xyz|.
 * The pivot squared is > 1/8 in the primary chart and >= 7/24 otherwise. */
static int extract(const double *r, double q[4])
{
    double trace = r[0] + r[4] + r[8];
    double skew[3] = {r[7]-r[5], r[2]-r[6], r[3]-r[1]};
    if (trace > -0.5) {
        q[0] = 1 + trace;
        for (int i = 0; i < 3; i++)
            q[i+1] = skew[i];
        return 0;
    }
    int a = r[4] > r[0] ? 1 : 0;
    if (r[8] > r[4*a])
        a = 2;
    q[0] = skew[a];
    for (int i = 0; i < 3; i++)
        q[i+1] = r[3*a+i] + r[3*i+a];
    q[a+1] += 1 - trace;
    return a+1;
}

/* Left multiply by the selected half-turn, apply (I-S)(I+S)^-1
 * with S = [-(x,y,z)/w]_cross, then undo the shift by row signs. */
static void cayley(const double q[4], int chart, double *r)
{
    double w = q[0], v[3] = {q[1], q[2], q[3]};
    if (chart) {
        int a = chart-1, b = (a+1)%3, c = (a+2)%3;
        w = -q[chart];
        v[a] = q[0];
        v[b] = -q[c+1];
        v[c] = q[b+1];
    }
    double inv = -1 / w, x = v[0]*inv, y = v[1]*inv, z = v[2]*inv;
    double f = 2 / (1 + x*x + y*y + z*z);
    r[0] = 1 - f*(y*y + z*z);
    r[1] = f*(x*y + z);
    r[2] = f*(x*z - y);
    r[3] = f*(x*y - z);
    r[4] = 1 - f*(x*x + z*z);
    r[5] = f*(y*z + x);
    r[6] = f*(x*z + y);
    r[7] = f*(y*z - x);
    r[8] = 1 - f*(x*x + y*y);
    if (chart)
        for (int i = 0; i < 9; i++)
            if (i/3 != chart-1)
                r[i] = -r[i];
}

static int pivot(const double q[4])
{
    if (7*q[0]*q[0] > dot(q+1, q+1))
        return 0;
    int k = fabs(q[2]) > fabs(q[1]) ? 2 : 1;
    return fabs(q[3]) > fabs(q[k]) ? 3 : k;
}

int of_hinge(const double rotation[9], double out[9], int *chart)
{
    if (!rotation || !out || !chart || !proper(rotation, 1e-12))
        return 1;
    double q[4];
    *chart = extract(rotation, q);
    cayley(q, *chart, out);
    return 0;
}

int of_blend(const double left[9], const double right[9], double distance,
             double half_width, double out[9])
{
    if (!left || !right || !out || !isfinite(distance) ||
        !(half_width > 0 && isfinite(half_width)) ||
        !proper(left, 1e-12) || !proper(right, 1e-12))
        return 1;
    if (fabs(distance) >= half_width) {
        memcpy(out, distance < 0 ? left : right, 9*sizeof(double));
        return 0;
    }
    double relative[9], q[4];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            relative[3*i+j] = dot(right+3*i, left+3*j);
    extract(relative, q);
    /* Normalised linear interpolation along the short arc. At a half-turn
     * extract() picks the largest axis component positive, ties x then y. */
    double u = 0.5*(1 + distance/half_width);
    double t = u*u*(3 - 2*u);
    double scale = t / sqrt(q[0]*q[0] + dot(q+1, q+1));
    if (q[0] < 0)
        scale = -scale;
    for (int i = 0; i < 4; i++)
        q[i] *= scale;
    q[0] += 1 - t;
    cayley(q, pivot(q), relative);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            const double *row = relative + 3*i;
            out[3*i+j] = row[0]*left[j] + row[1]*left[j+3] + row[2]*left[j+6];
        }
    return 0;
}

/* Near axis, fix q[0]=1 and solve D v = z, D = lambda I - K_xyz,
 * z = K_xyz,0. At a zero of lambda - K_00 - z^T v the dual slack
 * lambda I - K is PSD with null vector (1,v), provided D is positive
 * definite. Start at the upper bound for unit directions. Use at most
 * two Newton corrections, falling back to Jacobi for a weak pivot or
 * an unresolved Schur complement. */
static int near_axis(double k[4][4], double mass, double q[4])
{
    double lambda = mass;
    if (k[0][0] < 0.9*mass)
        return 0;
    for (int step = 0; step < 3; step++) {
        double a = lambda-k[1][1], b = -k[1][2], c = -k[1][3];
        double d = lambda-k[2][2], e = -k[2][3], f = lambda-k[3][3];
        double x = d*f-e*e, y = c*e-b*f, z = b*e-c*d;
        double u = a*f-c*c, v = b*c-a*e, w = a*d-b*b;
        double det = a*x + b*y + c*z;
        /* Sylvester's criterion plus a scale-relative determinant floor. */
        if (a <= 0 || w <= 0 || det <= 0.1*mass*mass*mass)
            return 0;
        double inv = 1 / det;
        const double *rhs = k[0]+1;
        q[0] = 1;
        q[1] = (x*rhs[0] + y*rhs[1] + z*rhs[2])*inv;
        q[2] = (y*rhs[0] + u*rhs[1] + v*rhs[2])*inv;
        q[3] = (z*rhs[0] + v*rhs[1] + w*rhs[2])*inv;
        double residual = lambda - k[0][0] - dot(rhs, q+1);
        if (fabs(residual) <= 8*DBL_EPSILON*mass)
            return 1;
        lambda -= residual / (1 + dot(q+1, q+1));
    }
    return 0;
}

/* Symmetric Jacobi sweeps for a 4 by 4 Gram SDP. A repeated leading
 * eigenvalue means the correspondences do not resolve a unique attitude. */
static int leading(double a[4][4], double scale, double q[4])
{
    double v[4][4] = {{1,0,0,0}, {0,1,0,0}, {0,0,1,0}, {0,0,0,1}};
    for (int sweep = 0; sweep < 16; sweep++) {
        int changed = 0;
        for (int i = 0; i < 3; i++) {
            for (int j = i+1; j < 4; j++) {
                double off = a[i][j];
                if (fabs(off) <= DBL_EPSILON*scale)
                    continue;
                changed = 1;
                double tau = (a[j][j] - a[i][i]) / (2*off);
                double t = copysign(1, tau) / (fabs(tau) + sqrt(1 + tau*tau));
                double c = 1 / sqrt(1 + t*t), s = t*c;
                a[i][i] -= t*off;
                a[j][j] += t*off;
                a[i][j] = a[j][i] = 0;
                for (int k = 0; k < 4; k++) {
                    double x = v[k][i], y = v[k][j];
                    v[k][i] = c*x - s*y;
                    v[k][j] = s*x + c*y;
                    if (k == i || k == j)
                        continue;
                    x = a[k][i];
                    y = a[k][j];
                    a[k][i] = a[i][k] = c*x - s*y;
                    a[k][j] = a[j][k] = s*x + c*y;
                }
            }
        }
        if (!changed) {
            int k = 0;
            for (int i = 1; i < 4; i++)
                if (a[i][i] > a[k][k])
                    k = i;
            for (int i = 0; i < 4; i++) {
                if (i != k && a[k][k] - a[i][i] <= 1e-12*scale)
                    return 2;
                q[i] = v[i][k];
            }
            return 0;
        }
    }
    return 2;
}

static double residual(const double *r, const double *x, const double *y)
{
    double e[3] = {dot(r,x)-y[0], dot(r+3,x)-y[1], dot(r+6,x)-y[2]};
    return sqrt(dot(e,e));
}

static int fit(size_t n, const double *source, const double *target,
               double huber, const double *previous, double *r, int *chart)
{
    double b[9] = {0}, correction[9] = {0}, mass = 0;
    for (size_t i = 0; i < n; i++) {
        const double *x = source + 3*i, *y = target + 3*i;
        double weight = 1;
        if (!previous) {
            if (!(fabs(dot(x,x)-1) <= 1e-10 && fabs(dot(y,y)-1) <= 1e-10))
                return 1;
        } else {
            double e = residual(previous, x, y);
            if (e > huber)
                weight = huber/e;
        }
        mass += weight;
        /* Long runs of identical normals can acquire a spurious eigenvalue
         * gap through summation error. Compensate when n epsilon approaches
         * the relative gap threshold. */
        for (int j = 0; j < 3; j++) {
            for (int k = 0; k < 3; k++) {
                int idx = 3*j+k;
                double term = (weight*y[j])*x[k];
                if (n > 512) {
                    term -= correction[idx];
                    double sum = b[idx] + term;
                    correction[idx] = (sum - b[idx]) - term;
                    b[idx] = sum;
                } else {
                    b[idx] += term;
                }
            }
        }
    }
    /* B = sum weight y x^T. Then tr(R(q)^T B) = q^T K q for |q|=1.
     * max tr(K W), W PSD, tr(W)=1 has the rank-one maximiser W=qq^T
     * for a leading eigenvector q. lambda_max I - K is dual feasible.
     * The fitted ray Gram matrix factors as (X R^T)(X R^T)^T. */
    double tr = b[0] + b[4] + b[8], q[4];
    double k[4][4] = {
        {tr, b[7]-b[5], b[2]-b[6], b[3]-b[1]},
        {b[7]-b[5], 2*b[0]-tr, b[1]+b[3], b[2]+b[6]},
        {b[2]-b[6], b[1]+b[3], 2*b[4]-tr, b[5]+b[7]},
        {b[3]-b[1], b[2]+b[6], b[5]+b[7], 2*b[8]-tr}
    };
    if (!near_axis(k, mass, q) && leading(k, mass, q))
        return 2;
    *chart = pivot(q);
    cayley(q, *chart, r);
    return 0;
}

int of_align(size_t n, const double *source, const double *target,
             double huber, double out[9], int *chart)
{
    if (!source || !target || !out || !chart || n < 2 ||
        n > SIZE_MAX / sizeof(double) / 3 ||
        !(huber == 0 || (huber >= 1e-12 && huber <= 2)))
        return 1;

    int status = fit(n, source, target, huber, NULL, out, chart);
    if (status || huber == 0)
        return status;
    for (int i = 0; i < 12; i++) {
        double previous[9];
        memcpy(previous, out, sizeof(previous));
        status = fit(n, source, target, huber, previous, out, chart);
        if (status)
            return status;
        double delta = 0;
        for (int j = 0; j < 9; j++) {
            double d = previous[j] - out[j];
            delta += d*d;
        }
        if (delta <= 1e-28)
            break;
    }
    return 0;
}

int of_align_batch(size_t count, size_t n, const double *source,
                   const double *targets, double huber, double *out)
{
    if (!count || n < 2 || !targets || !out ||
        count > SIZE_MAX / sizeof(double) / 9 ||
        n > SIZE_MAX / sizeof(double) / 3 / count)
        return 1;
    for (size_t i = 0; i < count; i++) {
        int chart;
        int status = of_align(n, source, targets + 3*n*i, huber, out + 9*i, &chart);
        if (status)
            return status;
    }
    return 0;
}
