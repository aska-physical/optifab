"""Frequency-domain scalar Helmholtz solver with PML and exact adjoint.

Solves   Laplacian(E) + k0^2 eps(x, y) E = -i omega J,   omega = k0  (c = 1),
time convention exp(-i omega t), outgoing waves exp(+i k r), Dirichlet outside
the PML.  Unknowns live at cell centres and eps is the cell average.

PML.  With s(x) = 1 + i sigma(x)/omega and Dxx = (1/s) d/dx (1/s) d/dx, the
discrete operator is  Dxx + Dyy  or  Dxx + Dyy + (h^2/6) Dxx Dyy,  multiplied
through by s_x s_y so that the matrix is complex symmetric for local mass terms.
Outside the PML it is exactly the five- or nine-point stencil.

Schemes: see ``stencils.HELMHOLTZ_SCHEMES``.  ``9pt-D4-M`` puts the correction in
a mass matrix, (I + h^2 Delta_5/12) k^2 eps E, instead of the local factor
(1 - (k h)^2/12).  In a uniform medium the two agree to leading order; where eps
varies only the mass-matrix form keeps the correction consistent.
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from .stencils import (HELMHOLTZ_SCHEMES, helmholtz_mass, helmholtz_mass_derivative,
                       is_nine_point)


def nested_dissection(nx, ny, leaf=6):
    """Geometric nested-dissection ordering of an nx-by-ny grid (width-1 separators
    are valid for both stencils)."""
    out = []
    stack = [("visit", np.arange(nx * ny).reshape(nx, ny))]
    while stack:
        kind, a = stack.pop()
        n, m = a.shape
        if kind == "emit" or (n <= leaf and m <= leaf):
            out.append(a.ravel())
        elif n >= m:
            c = n // 2
            stack += [("emit", a[c:c + 1]), ("visit", a[c + 1:]), ("visit", a[:c])]
        else:
            c = m // 2
            stack += [("emit", a[:, c:c + 1]), ("visit", a[:, c + 1:]), ("visit", a[:, :c])]
    return np.concatenate(out)


def pml_stretch(n, npml, h, omega, reflection=1e-8, order=3):
    """s at the n cell centres and at the n+1 faces."""
    def sigma(x):                        # x in cells, domain [0, n]
        d = np.maximum(0.0, np.maximum(npml - x, x - (n - npml))) / max(npml, 1)
        peak = -(order + 1) * np.log(reflection) / (2.0 * max(npml, 1) * h)
        return peak * d ** order
    return (1.0 + 1j * sigma(np.arange(n) + 0.5) / omega,
            1.0 + 1j * sigma(np.arange(n + 1.0)) / omega)


def _second_difference(s_face):
    """s * h^2 * Dxx = d (1/s) d, a symmetric tridiagonal matrix."""
    w = 1.0 / s_face
    return sp.diags([w[1:-1], -(w[:-1] + w[1:]), w[1:-1]], [-1, 0, 1], format="csr")


class HelmholtzSolver:
    """Fixed grid, frequency and scheme; refactorised for each permittivity."""

    def __init__(self, shape, h, k0, npml, scheme):
        if scheme not in HELMHOLTZ_SCHEMES:
            raise ValueError("unknown scheme %r" % (scheme,))
        self.shape, self.h, self.k0, self.scheme = tuple(shape), float(h), float(k0), scheme
        nx, ny = self.shape
        sx, fx = pml_stretch(nx, npml, h, k0)
        sy, fy = pml_stretch(ny, npml, h, k0)
        Tx, Ty = _second_difference(fx), _second_difference(fy)
        Sx, Sy = sp.diags(sx, format="csr"), sp.diags(sy, format="csr")
        self.stretch = np.multiply.outer(sx, sy).ravel()
        five = sp.kron(Tx, Sy, format="csr") + sp.kron(Sx, Ty, format="csr")
        self.stiffness = five + sp.kron(Tx, Ty, format="csr") / 6.0 if is_nine_point(scheme) else five
        self.mass = None
        if scheme == "9pt-D4-M":
            self.mass = (sp.diags(self.stretch, format="csr") + five / 12.0).tocsr()
        self.perm = nested_dissection(nx, ny)
        self._lu = None

    # -- assembly ---------------------------------------------------------
    def matrix(self, eps):
        """h^2 * s_x s_y * (discrete Helmholtz operator)."""
        k2h2 = (self.k0 * self.h) ** 2 * np.asarray(eps, float).ravel()
        if self.mass is not None:
            return (self.stiffness + self.mass @ sp.diags(k2h2, format="csr")).tocsr()
        return (self.stiffness
                + sp.diags(self.stretch * helmholtz_mass(self.scheme, k2h2), format="csr")).tocsr()

    def rhs(self, current):
        """Right-hand side for a current density J sampled at cell centres."""
        f = -1j * self.k0 * self.h ** 2 * np.asarray(current, complex).ravel()
        return self.mass @ f if self.mass is not None else self.stretch * f

    # -- solves -----------------------------------------------------------
    def factorize(self, eps):
        self.A = self.matrix(eps)
        Ap = self.A[self.perm][:, self.perm].tocsc()
        self._lu = spla.splu(Ap, permc_spec="NATURAL", diag_pivot_thresh=0.0,
                             options=dict(SymmetricMode=True))
        return self

    @property
    def factor_nnz(self):
        return int(self._lu.nnz)

    def solve(self, b, transpose=False):
        """Solve A x = b (or A^T x = b) with one step of iterative refinement."""
        A = self.A.T if transpose else self.A
        mode = "T" if transpose else "N"
        x = np.empty(b.shape, complex)
        x[self.perm] = self._lu.solve(b[self.perm], trans=mode)
        dx = np.empty(b.shape, complex)
        dx[self.perm] = self._lu.solve((b - A @ x)[self.perm], trans=mode)
        return x + dx

    def field(self, eps, current):
        return self.factorize(eps).solve(self.rhs(current)).reshape(self.shape)

    # -- adjoint ----------------------------------------------------------
    def permittivity_gradient(self, eps, E, dJ_dE):
        """Exact dJ/d eps for a real objective J(E).

        ``dJ_dE`` is the Wirtinger derivative, i.e. dJ = 2 Re(sum(dJ_dE * dE)).
        One transposed solve with the factorisation already held.
        """
        lam = self.solve(np.asarray(dJ_dE, complex).ravel(), transpose=True)
        E = np.asarray(E).ravel()
        scale = (self.k0 * self.h) ** 2
        if self.mass is not None:
            g = (self.mass.T @ lam) * E
        else:
            k2h2 = scale * np.asarray(eps, float).ravel()
            g = lam * self.stretch * helmholtz_mass_derivative(self.scheme, k2h2) * E
        return (-2.0 * scale * g.real).reshape(self.shape)
