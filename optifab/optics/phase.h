#ifndef OPTIFAB_PHASE_H
#define OPTIFAB_PHASE_H

#include <stddef.h>
#include <stdint.h>

enum of_phase_status {
    OF_PHASE_OK = 0,
    OF_PHASE_INVALID = 1,
    OF_PHASE_RANK = 2,
    OF_PHASE_MEMORY = 3,
    OF_PHASE_NO_CONSENSUS = 4
};

/* Fit a total-degree <= 4 optical wavefront. Each disjoint buffer holds h*w
 * elements in row-major order. aperture == NULL selects the whole rectangle.
 * At nonzero aperture pixels supply wrapped radians in [-pi,pi] or NaN (dead).
 * tol in (0,pi) bounds the absolute circular residual of accepted samples.
 *
 * phase is the smooth fit with its value at the geometric centre in (-pi,pi].
 * wraps counts full turns added to each accepted reading. For rejected or dead
 * pixels (outlier=1) it is inferred from phase alone using (-pi,pi]. Outside
 * the aperture the outputs are NaN, 0, 0. NO_CONSENSUS also returns these
 * outputs for diagnosis if rejections exceed 25% of the active aperture
 * (rounded to the nearest pixel, ties up).
 * Other failures leave output unspecified. The fit requires enough independent
 * horizontal and vertical chords and cannot identify aliased phase ramps. */
int of_unwrap(size_t h, size_t w, const double *wrapped, const uint8_t *aperture,
              double tol, double *phase, int32_t *wraps, uint8_t *outlier);

#endif
