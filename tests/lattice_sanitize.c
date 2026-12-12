/* Standalone sanitizer driver. Exercise all three grids and both output modes. */
#include <stdio.h>
#include "../studies/lattice/kernel.c"

static int run(int n, double *x, double *blocks, double *geometric, double *result)
{
    return lattice(n, x, 0.125, 0.5, 0.125, blocks, geometric, result);
}

int main(void)
{
    double x[] = {1, 1.5, 2, 0.125, 0, -0.25};
    double blocks[64*9], material[64*9], geometric[64*9], out[7], trial[7];
    for (int n = 1; n <= 4; n *= 2) {
        if (run(n, x, material, geometric, NULL) != OK ||
            run(n, x, blocks, NULL, out) != OK) return 1;
        for (int i = 0; i < 9*n*n*n; ++i)
            if (blocks[i] != material[i] + geometric[i]) return 2;
        const double h = 0x1p-18;
        for (int i = 0; i < 6; ++i) {
            x[i] += h;
            if (run(n, x, blocks, NULL, trial) != OK) return 3;
            const double plus = trial[0];
            x[i] -= 2*h;
            if (run(n, x, blocks, NULL, trial) != OK) return 4;
            x[i] += h;
            if (fabs((plus - trial[0]) / (2*h) - out[i+1]) > 1e-8) return 5;
        }
    }

    /* Two negative transverse modes give a positive determinant. */
    double leak[] = {1, 1, 1, 7./16, 7./16, 7./16};
    if (run(2, leak, blocks, NULL, out) != OK ||
        run(4, leak, blocks, NULL, out) != NON_POSITIVE ||
        run(4, leak, material, geometric, NULL) != OK) return 6;
    if (run(3, x, blocks, NULL, out) != INVALID ||
        run(1, x, blocks, geometric, out) != INVALID ||
        run(1, x, blocks, NULL, NULL) != INVALID) return 7;
    x[0] = NAN;
    if (run(1, x, blocks, NULL, out) != INVALID) return 8;
    puts("C11 lattice checks passed");
    return 0;
}
