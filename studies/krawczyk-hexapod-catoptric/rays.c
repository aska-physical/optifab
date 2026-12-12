/* Two-bounce proposals. Each input pair t h emits four multi-start
 * candidates and two single-start baselines. No certificates here. */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

typedef struct { double q[4]; } Ray;
typedef void (*System)(double, double, Ray, double[4], double[4][4]);

static Ray seed(double u, double v)
{
    double d = 1 + u*u + v*v;
    return (Ray){{2*u/d, 2*v/d, u, v}};
}

/* At focus the first reflection is axial. Multiply both transverse
 * mismatches by D. The two remaining equations enforce collinearity
 * at the second mirror. The checker separately tests orientation. */
static void focused(double t, double h, Ray r, double f[4], double j[4][4])
{
    double x = r.q[0], y = r.q[1], u = r.q[2], v = r.q[3];
    double s = u*u + v*v, d = 1+s, z = 1-s;
    double g = 4*h*z - 2*d, dg = -8*h - 4;
    double b = t*(4*d + 8*z) + u*dg;
    f[0] = x*d - 2*u;
    f[1] = y*d - 2*v;
    f[2] = t*(d*d - 2*z*z) + u*g;
    f[3] = v*g;
    double jac[4][4] = {
        {d, 0, 2*x*u-2, 2*x*v},
        {0, d, 2*y*u, 2*y*v-2},
        {0, 0, g + b*u, b*v},
        {0, 0, dg*u*v, g + dg*v*v}
    };
    memcpy(j, jac, sizeof jac);
}

/* For the displaced source the first reflection is no longer vertical.
 * Keep both two-dimensional mirror charts in the vector reflection law. */
static void displaced(double t, double h, Ray r, double f[4])
{
    const double s = 0.999;
    double x = r.q[0], y = r.q[1], u = r.q[2], v = r.q[3];
    double d = 1 + u*u + v*v, w = (x*x+y*y)/4;
    double nx = 2*u/d, ny = 2*v/d, nz = (2-d)/d;
    double ax = nx-x, ay = ny-y, az = 3+nz-w;
    double twice = 2*(ax*nx + ay*ny + az*nz);
    double bx = ax-twice*nx, by = ay-twice*ny, bz = az-twice*nz;
    double g = w*w + (3-s)*w + s;
    f[0] = ax*g - az*x*(1-s);
    f[1] = ay*g - az*y*(1-s);
    f[2] = (t-nx)*bz - (h-nz)*bx;
    f[3] = -ny*bz - (h-nz)*by;
}

static void defocused(double t, double h, Ray r, double f[4], double j[4][4])
{
    displaced(t, h, r, f);
    for (int k = 0; k < 4; ++k) {
        const double delta = 1e-6;
        Ray plus = r, minus = r;
        plus.q[k] += delta;
        minus.q[k] -= delta;
        double upper[4], lower[4];
        displaced(t, h, plus, upper);
        displaced(t, h, minus, lower);
        for (int i = 0; i < 4; ++i) j[i][k] = (upper[i]-lower[i])/(2*delta);
    }
}

static double norm2(const double f[4])
{
    double n = 0;
    for (int i = 0; i < 4; ++i) n += f[i]*f[i];
    return n;
}

static int solve(double a[4][5], double step[4])
{
    for (int i = 0; i < 4; ++i) {
        int pivot = i;
        for (int k = i+1; k < 4; ++k)
            if (fabs(a[k][i]) > fabs(a[pivot][i])) pivot = k;
        if (!(fabs(a[pivot][i]) > DBL_MIN)) return 0;
        for (int k = i; k < 5; ++k) {
            double tmp = a[i][k];
            a[i][k] = a[pivot][k];
            a[pivot][k] = tmp;
        }
        for (int k = i+1; k < 4; ++k) {
            double m = a[k][i] / a[i][i];
            for (int l = i+1; l < 5; ++l) a[k][l] -= m*a[i][l];
        }
    }
    for (int i = 3; i >= 0; --i) {
        double z = a[i][4];
        for (int k = i+1; k < 4; ++k) z -= a[i][k]*step[k];
        step[i] = z/a[i][i];
        if (!isfinite(step[i])) return 0;
    }
    return 1;
}

/* Newton halves its step until the squared residual decreases.
 * LM solves (J^T J + lambda I) step = -J^T f and adapts lambda. */
static Ray iterate(System evaluate, double t, double h, Ray r, int lm)
{
    double lambda = 1e-3;
    for (int it = 0; it < 80; ++it) {
        double f[4], j[4][4], a[4][5] = {{0}}, step[4];
        evaluate(t, h, r, f, j);
        double cost = norm2(f);
        if (cost <= 1e-26) break;
        for (int i = 0; i < 4; ++i) {
            if (lm) {
                a[i][i] = lambda;
                for (int k = 0; k < 4; ++k) {
                    for (int l = 0; l < 4; ++l) a[i][l] += j[k][i]*j[k][l];
                    a[i][4] -= j[k][i]*f[k];
                }
            } else {
                for (int k = 0; k < 4; ++k) a[i][k] = j[i][k];
                a[i][4] = -f[i];
            }
        }
        if (!solve(a, step)) break;
        int accepted = 0;
        for (double scale = 1; scale >= (lm ? 1 : 0x1p-24); scale *= 0.5) {
            Ray test;
            for (int k = 0; k < 4; ++k) test.q[k] = r.q[k] + scale*step[k];
            evaluate(t, h, test, f, j);
            if (norm2(f) < cost) {
                r = test;
                accepted = 1;
                break;
            }
        }
        if (!lm && !accepted) break;
        lambda = accepted ? lambda/3 : lambda*10;
    }
    return r;
}

static void report(const char *name, long double t, long double h,
                   long double x, long double y, long double u, long double v)
{
    long double s = u*u + v*v, d = 1+s, z = 1-s, g = 4*h*z - 2*d;
    long double e1 = fmaxl(fabsl(x*d - 2*u), fabsl(y*d - 2*v));
    long double e2 = fmaxl(fabsl(t*(d*d - 2*z*z) + u*g), fabsl(v*g));
    printf("%s %.20Lg %.20Lg %.20Lg %.20Lg %.9Le\n", name, x, y, u, v, fmaxl(e1,e2));
}

/* The meridional plane y=v=0 is invariant. Polish only the remaining
 * quartic there, then reconstruct x from the axial first reflection. */
static void discover(long double t, long double h, int defocus)
{
    const char *name[] = {"chief", "twin", "ghost", "back"};
    const double start[] = {0.15, 0.25, -0.30, -80};
    for (int i = 0; i < (defocus ? 3 : 4); ++i) {
        if (defocus) {
            Ray r = iterate(defocused, t, h, seed(start[i], 0.01), 0);
            double f[4], residual = 0;
            displaced(t, h, r, f);
            for (int k = 0; k < 4; ++k) residual = fmax(residual, fabs(f[k]));
            printf("%s %.17g %.17g %.17g %.17g %.9e\n",
                   name[i], r.q[0], r.q[1], r.q[2], r.q[3], residual);
            continue;
        }
        Ray r = iterate(focused, t, h, seed(start[i], 0), 0);
        long double u = r.q[2];
        for (int k = 0; k < 6; ++k) {
            long double d = 1+u*u, z = 1-u*u, g = 4*h*z - 2*d;
            long double f = t*(d*d - 2*z*z) + u*g;
            long double df = t*(4*d + 8*z)*u + g - (8*h + 4)*u*u;
            if (df == 0 || f == 0) break;
            u -= f/df;
        }
        report(name[i], t, h, 2*u/(1+u*u), 0, u, 0);
    }
}

int main(int argc, char **argv)
{
    int defocus = argc == 2 && strcmp(argv[1], "--defocus") == 0;
    int probe = argc == 2 && strcmp(argv[1], "--probe") == 0;
    if (argc != 1 && !defocus && !probe) return 2;
    const char *method[] = {"newton", "lm"};
    const double starts[][2] = {
        {0.15, 0.01}, {0.199, -0.001}, {0.2, 0}, {0.201, 0.001},
        {0.25, -0.01}, {0.10, 0.15}, {0.35, -0.15}, {-0.25, 0.10}
    };
    size_t n = 0;
    long double t, h;
    int fields;
    while ((fields = scanf("%Lf%Lf", &t, &h)) == 2) {
        if (!(fabsl(t) < 1 && fabsl(h) < 1)) return 2;
        Ray initial;
        if (probe) {
            /* Replay a supplied start on either side of a basin boundary. */
            double u, v;
            if (scanf("%lf%lf", &u, &v) != 2 || !(u*u + v*v <= 0.16)) return 2;
            initial = seed(u, v);
        } else {
            discover(t, h, defocus);
            if (defocus) continue;
            size_t k = n++ % (sizeof starts / sizeof starts[0]);
            initial = seed(starts[k][0], starts[k][1]);
        }
        for (int lm = 0; lm <= 1; ++lm) {
            Ray r = iterate(focused, t, h, initial, lm);
            report(method[lm], t, h, r.q[0], r.q[1], r.q[2], r.q[3]);
        }
    }
    return fields == EOF && !ferror(stdin) && !fflush(stdout) && !ferror(stdout) ? 0 : 2;
}
