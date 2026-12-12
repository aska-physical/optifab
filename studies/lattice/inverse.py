"""Inverse design of a supported periodic truss in a rotated load frame."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

import numpy as np

from optifab.lattice import B, B0, C, release, sectors

EYE = np.eye(3)
# Map area and prestress increments to the three Γ stiffness increments.
GAMMA = np.hstack((EYE, 1 - EYE))
START = np.array([1.5, 1.5, 1.5, 0.2, 0.2, 0.2])
MASS = 0.012
EFFORT = 0.05
MU = 0.0002
SLACK = 0.0002
TOL = 1e-7
BUDGET = 80


@lru_cache(maxsize=3)
def _basis(phases):
    """Constant link contributions and the six exact affine derivatives."""
    k = np.array(sectors(phases)) * (4 // phases)
    face = 1 - np.eye(3, dtype=int)
    weights = np.array([0, 2, 4, 2])
    w = weights[(k @ face) % 4]
    p = face[:, :, None] * face[:, None, :] / 2
    # One body diagonal connects the two parity classes of the face links.
    body = weights[k.sum(axis=1) % 4] * float(B0) / 3
    fixed = float(B) * np.einsum("ki,ipq->kpq", w, p) + body[:, None, None]
    axial = EYE[:, :, None] * EYE[:, None, :]
    dt = EYE - axial - float(C) * w[:, :, None, None] * (EYE - p)
    return fixed, np.concatenate((np.broadcast_to(axial, dt.shape), dt), axis=1)


def assemble(theta, phases):
    """Return material and geometric contributions in the material frame."""
    if type(phases) is not int or phases not in (1, 2, 4):
        raise ValueError("expected one, two or four phases")
    x = np.asarray(theta)
    if x.shape != (6,) or x.dtype.kind not in "iuf":
        raise ValueError("expected six real design coordinates")
    x = x.astype(float, copy=False)
    if not np.isfinite(x).all() or min(x[:3]) <= 0:
        raise ValueError("expected six finite coordinates with positive stiffness")
    fixed, dk = _basis(phases)
    material = fixed + np.diag(x[:3])
    geometric = np.einsum("i,kipq->kpq", x[3:], dk[:, 3:])
    return material, geometric


def python_kernel(theta, phases):
    """Reference evaluation of −mean log det K and its adjoint gradient."""
    material, geometric = assemble(theta, phases)
    k = material + geometric
    pivots = np.linalg.cholesky(k).diagonal(axis1=1, axis2=2)
    phi = -2 * np.log(pivots).sum() / len(k)
    grad = -np.einsum("kpq,kiqp->i", np.linalg.inv(k), _basis(phases)[1]) / len(k)
    if not np.isfinite(k).all() or not np.isfinite(phi) or not np.isfinite(grad).all():
        raise ValueError("nonfinite barrier")
    return k, phi, grad


@dataclass(frozen=True)
class Target:
    """Columns of frame are material axes. Each load has a desired displacement."""
    frame: np.ndarray
    loads: np.ndarray
    desired: np.ndarray

    def __post_init__(self):
        for key in ("frame", "loads", "desired"):
            field = np.asarray(getattr(self, key))
            if field.shape != (3, 3) or field.dtype.kind not in "iuf":
                raise ValueError("expected finite real 3 × 3 matrices")
            field = field.astype(float)
            if not np.isfinite(field).all():
                raise ValueError("nonfinite target")
            field.flags.writeable = False
            object.__setattr__(self, key, field)
        if (np.linalg.det(self.frame) <= 0 or
                np.max(np.abs(self.frame.T @ self.frame - EYE)) > 1e-12):
            raise ValueError("expected a proper orthonormal frame")

    def rotated(self, r):
        return Target(r @ self.frame, r @ self.loads, r @ self.desired)


def rotation(rng):
    """Haar frame by QR with positive diagonal, conditioned to be proper."""
    q, r = np.linalg.qr(rng.normal(size=(3, 3)))
    q *= np.sign(r.diagonal())
    if np.linalg.det(q) < 0:
        q[:, 2] *= -1
    return q


def targets(seed, count):
    rng = np.random.default_rng(seed)
    for _ in range(count):
        frame = rotation(rng)
        loads = rotation(rng) * rng.uniform(0.8, 1.2, 3)
        stiffness = rng.uniform(1.65, 2.8) * rng.uniform(0.85, 1.15, 3)
        desired = (frame / stiffness) @ (frame.T @ loads)
        yield Target(frame, loads, desired)


def objective(x, k0, loads, desired):
    """Mass, prestress effort and displacement mismatch in material coordinates."""
    # K(0) is diagonal. Solve K U = F and Kᵀ Λ = U − U* column by column.
    s = k0.diagonal()[:, None]
    u = loads / s
    error = u - desired
    adjoint = error / s
    value = MASS * x[:3].sum() + (EFFORT * (x[3:] @ x[3:]) + (error * error).sum()) / 2
    grad = -((adjoint * u).sum(axis=1) @ GAMMA)
    grad[:3] += MASS
    grad[3:] += EFFORT * x[3:]
    return value, grad, u


def metric(frame, loads, radial):
    """Pull the response Gauss–Newton metric back to the six design variables."""
    s = GAMMA @ START
    u = loads / s[:, None]
    if radial:
        # In the material frame the full Frobenius Gram reduces to three radii.
        gram = np.diag(np.sum(u * u, axis=1) / s**2)
    else:
        # Jacobi in the nine lab stiffness coordinates drops cross terms in
        # K^{-2} ⊗ UUᵀ before restriction to the physical design subspace.
        v = (frame**2) @ (1 / s**2)
        w = np.sum((frame @ u)**2, axis=1)
        gram = (frame.T @ (v[:, None] * frame)) * (frame.T @ (w[:, None] * frame))
    return GAMMA.T @ gram @ GAMMA + np.diag([0.001]*3 + [EFFORT + 0.001]*3)


@dataclass(frozen=True)
class Step:
    theta: np.ndarray
    objective: float
    response: np.ndarray
    loss: float
    gradient: np.ndarray

    def exact(self):
        """Keep the actual binary64 coordinates, without decimal rounding."""
        return tuple(map(Fraction.from_float, self.theta.tolist()))


def evaluate(x, phases, kernel, frame, loads, desired):
    """Evaluate a feasible trial. Log slacks enforce positive bar rest lengths."""
    a, t = x[:3], x[3:]
    anchor, link = a - t, t + float(B / C)
    if min(a) <= 0 or min(anchor) <= 0 or min(link) <= 0:
        raise np.linalg.LinAlgError("nonpositive stiffness or rest length")
    k, phi, dphi = kernel(x, phases)
    value, grad, u = objective(x, k[0], loads, desired)
    loss = value + MU * phi - SLACK * np.log(a * anchor * link).sum()
    grad += MU * dphi
    grad[:3] -= SLACK * (1 / a + 1 / anchor)
    grad[3:] += SLACK * (1 / anchor - 1 / link)
    if not np.isfinite(loss) or not np.isfinite(grad).all():
        raise ValueError("nonfinite trial")
    return Step(x, value, frame @ u, loss, grad)


def optimize(target, phases, radial, kernel=python_kernel):
    """Inverse BFGS with strict interior Armijo backtracking. Return all accepted steps."""
    q = target.frame
    loads, desired = q.T @ target.loads, q.T @ target.desired
    args = (phases, kernel, q, loads, desired)
    step = evaluate(START.copy(), *args)
    history = [step]
    h = np.linalg.inv(metric(q, loads, radial))
    for _ in range(BUDGET):
        if np.max(np.abs(step.gradient)) <= TOL:
            break
        direction = -(h @ step.gradient)
        for _ in range(40):
            try:
                trial = evaluate(step.theta + direction, *args)
                if trial.loss <= step.loss + 1e-4 * (step.gradient @ direction):
                    break
            except np.linalg.LinAlgError:
                pass
            direction *= 0.5
        else:
            raise ArithmeticError("no feasible descent step")
        s = trial.theta - step.theta
        y = trial.gradient - step.gradient
        sy = s @ y
        if sy > 0:
            hy = h @ y
            h += ((1 + y @ hy / sy) * np.outer(s, s) - np.outer(s, hy) - np.outer(hy, s)) / sy
        step = trial
        history.append(step)
    if np.max(np.abs(step.gradient)) > TOL:
        raise ArithmeticError("iteration budget exhausted")
    return history


def design(target, kernel=python_kernel) -> tuple[Fraction, ...]:
    """Return a converged four-phase design only after exact release."""
    x = optimize(target, 4, True, kernel)[-1].exact()
    if not release(x):
        raise ArithmeticError("exact four-phase release refused")
    return x
