#include "alignment.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "alignment line %d failed: %s\n", __LINE__, #expr); \
    return 1; \
} } while (0)

static double error(const double *a, const double *b)
{
    double sum = 0;
    for (int i = 0; i < 9; i++)
        sum += (a[i] - b[i]) * (a[i] - b[i]);
    return sqrt(sum);
}

int main(void)
{
    const double eye[] = {1,0,0, 0,1,0, 0,0,1};
    const double flip[] = {-1,0,0, 0,-1,0, 0,0,1};
    const double quarter[] = {0,-1,0, 1,0,0, 0,0,1};
    const double malformed[] = {1,0,0, 0,1,0, 0,0,-1};
    const double missing[] = {1,0,0, 0,1,0, NAN,0,1};
    double out[18];
    int chart;

    CHECK(of_hinge(malformed, out, &chart) == 1);
    CHECK(of_hinge(missing, out, &chart) == 1);
    CHECK(of_hinge(eye, out, NULL) == 1);
    CHECK(of_align(3, eye, malformed, 0, out, &chart) == 2);
    CHECK(of_align(3, eye, missing, 0, out, &chart) == 1);
    CHECK(of_align(3, eye, eye, NAN, out, &chart) == 1);
    CHECK(of_align(1, eye, eye, 0, out, &chart) == 1);
    CHECK(of_align(SIZE_MAX, eye, eye, 0, out, &chart) == 1);
    CHECK(of_align_batch(SIZE_MAX, 3, eye, eye, 0, out) == 1);
    CHECK(of_align_batch(2, SIZE_MAX, eye, eye, 0, out) == 1);
    CHECK(of_blend(eye, flip, 0, 0, out) == 1);
    CHECK(of_blend(eye, flip, -INFINITY, 1, out) == 1);
    CHECK(of_blend(eye, malformed, 0, 1, out) == 1);

    /* A half-turn about z has two geodesics. The tie picks +z. */
    CHECK(of_blend(eye, flip, 0, 1, out) == 0);
    CHECK(error(out, quarter) < 1e-14);
    CHECK(of_blend(quarter, flip, -1, 1, out) == 0);
    CHECK(error(out, quarter) == 0);
    CHECK(of_blend(quarter, flip, 2, 1, out) == 0);
    CHECK(error(out, flip) == 0);

    for (int k = 0; k < 3; k++) {
        double r[] = {-1,0,0, 0,-1,0, 0,0,-1};
        r[4*k] = 1;
        CHECK(of_hinge(r, out, &chart) == 0 && chart == k+1);
        CHECK(error(out, r) < 1e-14);
        CHECK(of_align(2, eye, r, 0, out, &chart) == 0 && chart == k+1);
        CHECK(error(out, r) < 1e-14);
    }
    /* End-to-end calibration for a rotating triad and two oblique rays. */
    const double source[] = {0.6,0.8,0, 0,-0.6,0.8};
    for (int i = -1024; i <= 1024; i++) {
        double angle = i*acos(-1.0)/1024, c = cos(angle), s = sin(angle);
        double r[] = {c,0,s, 0,1,0, -s,0,c};
        double target[] = {0.6*c,0.8,-0.6*s, 0.8*s,-0.6,0.8*c};
        double batch[] = {c,0,-s, 0,1,0, s,0,c, 1,0,0, 0,1,0, 0,0,1};
        CHECK(of_hinge(r, out, &chart) == 0);
        CHECK(chart == (1+2*c > -0.5 ? 0 : 2));
        CHECK(error(out, r) < 1e-13);
        CHECK(of_align(2, source, target, 0, out, &chart) == 0);
        CHECK(error(out, r) < 1e-13);
        CHECK(of_align_batch(2, 3, eye, batch, 0, out) == 0);
        CHECK(error(out, r) < 1e-13 && error(out+9, eye) < 1e-13);
    }
    const double parallel[] = {1,0,0, -1,0,0};
    CHECK(of_align(2, parallel, parallel, 0, out, &chart) == 2);
    static double repeated[3*500000];
    for (size_t i = 0; i < 500000; i++) {
        repeated[3*i] = 0.6;
        repeated[3*i+1] = 0.8;
    }
    CHECK(of_align(3, repeated, repeated, 0, out, &chart) == 2);
    CHECK(of_align(500000, repeated, repeated, 0, out, &chart) == 2);
    /* One bad return amid four consistent directions. */
    const double x[] = {1,0,0, 0,1,0, 0,0,1, 0.6,0.8,0, 1,0,0};
    const double y[] = {1,0,0, 0,1,0, 0,0,1, 0.6,0.8,0, 0,1,0};
    CHECK(of_align(5, x, y, 0, out, &chart) == 0);
    CHECK(of_align(5, x, y, 0.001, out+9, &chart) == 0);
    CHECK(error(out+9, eye) < 0.01*error(out, eye));
    return 0;
}
