/* Six-strut discovery only.  Input per leg: Axyz Bxyz squared_length.
 * Output per candidate: chart ux uy uz px py pz.  No root count is assumed. */
#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { STARTS = 16384, STAGES = 8, CAPACITY = 64 };

typedef struct { double x, y, z; } Vec;
typedef struct { double s; Vec v; } Quat;
typedef struct { Quat q; Vec p; } Pose;
typedef struct { Vec a, b; double squared; } Leg;

static Vec add(Vec a, Vec b) { return (Vec){a.x+b.x, a.y+b.y, a.z+b.z}; }
static Vec sub(Vec a, Vec b) { return (Vec){a.x-b.x, a.y-b.y, a.z-b.z}; }
static Vec scale(Vec a, double s) { return (Vec){s*a.x, s*a.y, s*a.z}; }
static double dot(Vec a, Vec b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
static Vec cross(Vec a, Vec b)
{
    return (Vec){a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x};
}

static Vec rotate(Quat q, Vec b)
{
    Vec t = add(scale(b, q.s), cross(q.v, b));
    return add(b, scale(cross(q.v, t), 2));
}

/* Left retraction by the stereographic quaternion at u = omega / 4.
 * Keep a continuous lift while iterating; choose the bounded output chart last. */
static Quat turn(Quat q, Vec omega)
{
    Vec u = scale(omega, 0.25);
    double r = dot(u, u);
    double s = (1-r)*q.s - 2*dot(u, q.v);
    Vec v = add(scale(q.v, 1-r), scale(add(scale(u, q.s), cross(u, q.v)), 2));
    double k = 1/sqrt(s*s + dot(v, v));
    return (Quat){k*s, scale(v, k)};
}

/* Gaussian elimination with partial pivoting. */
static int solve(double a[6][7], double x[6])
{
    for (int j = 0; j < 6; ++j) {
        int p = j;
        for (int i = j+1; i < 6; ++i)
            if (fabs(a[i][j]) > fabs(a[p][j])) p = i;
        if (!(fabs(a[p][j]) > 1e-14)) return 0;
        for (int k = j; k <= 6; ++k) {
            double tmp = a[j][k];
            a[j][k] = a[p][k];
            a[p][k] = tmp;
        }
        for (int i = j+1; i < 6; ++i) {
            double f = a[i][j]/a[j][j];
            for (int k = j+1; k <= 6; ++k)
                a[i][k] -= f*a[j][k];
        }
    }
    for (int j = 5; j >= 0; --j) {
        double b = a[j][6];
        for (int k = j+1; k < 6; ++k) b -= a[j][k]*x[k];
        x[j] = b/a[j][j];
    }
    return 1;
}

/* The spatial twist Jacobian for half the squared lengths has rows
 * (Rb cross d, d), with d = Rb + p - a. */
static int correct(Pose *pose, const Leg leg[6], const double target[6])
{
    for (int iter = 0; iter < 48; ++iter) {
        double a[6][7], x[6], err = 0;
        for (int i = 0; i < 6; ++i) {
            Vec b = rotate(pose->q, leg[i].b);
            Vec d = add(sub(pose->p, leg[i].a), b);
            Vec m = cross(b, d);
            a[i][0] = m.x; a[i][1] = m.y; a[i][2] = m.z;
            a[i][3] = d.x; a[i][4] = d.y; a[i][5] = d.z;
            a[i][6] = (target[i] - dot(d, d))/2;
            err = fmax(err, fabs(a[i][6]));
        }
        if (!solve(a, x)) return 0;
        Vec w = {x[0], x[1], x[2]}, t = {x[3], x[4], x[5]};
        double step = dot(w,w) + dot(t,t);
        if (!(step < 1e8)) return 0;
        pose->q = turn(pose->q, w);
        pose->p = add(pose->p, t);
        if (err < 1e-13 && step < 1e-16) return 1;
    }
    return 0;
}

static double sample(void)
{
    static uint32_t s = 42;
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s * 0x1p-31 - 1;
}

static Vec ball(void)
{
    Vec v;
    do {
        v.x = sample();
        v.y = sample();
        v.z = sample();
    } while (dot(v,v) >= 1 || dot(v,v) == 0);
    return v;
}

/* Uniform quaternion lift and a direction for the first leg. */
static Pose start(Leg first)
{
    Vec v;
    double s, k;
    do {
        v = ball();
        s = sample();
        k = s*s + dot(v,v);
    } while (k >= 1);
    k = 1/sqrt(k);
    Quat q = {k*s, scale(v, k)};
    Vec d = ball();
    Vec p = add(sub(first.a, rotate(q, first.b)), scale(d, sqrt(first.squared/dot(d,d))));
    return (Pose){q, p};
}

/* H_i(X,t) = |R b_i + p - a_i|^2 - [(1-t) L_i(start) + t L_i(goal)].
 * The first Newton step at each new t is the tangent predictor for this
 * linear homotopy (up to the previous residual). Real paths can be lost
 * or switch branches; the endpoint list is only a source of proposals. */
static int track(Pose *p, const Leg leg[6], int stages)
{
    double initial[6], target[6];
    for (int i = 0; i < 6; ++i) {
        Vec d = add(sub(p->p, leg[i].a), rotate(p->q, leg[i].b));
        initial[i] = dot(d, d);
    }
    for (int j = 1; j <= stages; ++j) {
        double t = (double)j/stages;
        for (int i = 0; i < 6; ++i)
            target[i] = (1-t)*initial[i] + t*leg[i].squared;
        if (!correct(p, leg, target)) return 0;
    }
    return 1;
}

/* Coarse proposal deduplication on SE(3), invariant under q -> -q. */
static int duplicate(Pose p, const Pose *found, int n)
{
    for (int i = 0; i < n; ++i) {
        Vec d = sub(p.p, found[i].p);
        Quat q = found[i].q;
        double c = q.s*p.q.s + dot(q.v, p.q.v);
        if (dot(d,d) < 1e-14 && fabs(c) > 1 - 1e-14) return 1;
    }
    return 0;
}

static int read_number(double *value)
{
    char token[128], *end;
    size_t n = 0;
    int ch;
    do { ch = getchar(); } while (isspace(ch));
    while (ch != EOF && !isspace(ch)) {
        if (n == sizeof(token)-1 || ch == 0) return 0;
        token[n++] = (char)ch;
        ch = getchar();
    }
    token[n] = '\0';
    errno = 0;
    *value = strtod(token, &end);
    return !errno && end != token && !*end && isfinite(*value);
}

int main(void)
{
    Leg leg[6];
    for (int i = 0; i < 6; ++i) {
        Vec *a = &leg[i].a, *b = &leg[i].b;
        if (!read_number(&a->x) || !read_number(&a->y) || !read_number(&a->z) ||
            !read_number(&b->x) || !read_number(&b->y) || !read_number(&b->z) ||
            !read_number(&leg[i].squared) || leg[i].squared <= 0)
            return 2;
    }
    char extra;
    if (scanf(" %c", &extra) != EOF || ferror(stdin)) return 2;

    Pose found[CAPACITY];
    int n = 0;
    for (int seed = 0; seed < STARTS; ++seed) {
        Pose p = start(leg[0]);
        int stages = seed % 4 == 0 ? STAGES : 1;
        if (!track(&p, leg, stages) || duplicate(p, found, n)) continue;
        if (n == CAPACITY) return 3;
        found[n++] = p;
        Vec u = scale(p.q.v, 1/(1 + fabs(p.q.s)));
        printf("%d %.17g %.17g %.17g %.17g %.17g %.17g\n",
               p.q.s < 0, u.x, u.y, u.z, p.p.x, p.p.y, p.p.z);
    }
    return fflush(stdout) == EOF || ferror(stdout);
}
