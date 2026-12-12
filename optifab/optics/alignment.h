#ifndef OPTIFAB_ALIGNMENT_H
#define OPTIFAB_ALIGNMENT_H

#include <stddef.h>

/* Row-major matrices act on column vectors. All pointers are required.
 * Keep output storage separate from inputs. Status 0 indicates success,
 * 1 invalid input, 2 an unresolved or non-unique rotation. Ignore outputs
 * on errors (a batch may have written a prefix). */

/* Round-trip a proper rotation through bounded Cayley coordinates.
 * Chart 0 uses the identity, charts 1..3 use half-turns about x, y, z. */
int of_hinge(const double rotation[9], double out[9], int *chart);

/* Fit R source[i] ~ target[i] to n >= 2 oriented unit directions, xyz
 * triples, squared norms within 1e-10 of unity. Use huber = 0 for least
 * squares or a chord threshold in [1e-12, 2] for at most 12 Huber updates.
 * Use well-spread reference rays. Nearly collinear fits can lose precision
 * before the solver refuses a leading gap <= 1e-12 times total weight. */
int of_align(size_t n, const double *source, const double *target,
             double huber, double out[9], int *chart);

/* As above for a fixed reference with count sets of n target directions.
 * The output has shape (count, 3, 3). */
int of_align_batch(size_t count, size_t n, const double *source,
                   const double *targets, double huber, double *out);

/* Spatial transition between two rotations. Use signed distance from the
 * seam (positive towards right) and a finite, positive half-width in the
 * same units. The map is C1 in distance with fixed endpoint rotations. */
int of_blend(const double left[9], const double right[9], double distance,
             double half_width, double out[9]);

#endif
