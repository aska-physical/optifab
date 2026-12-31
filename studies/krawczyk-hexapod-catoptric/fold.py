"""Exact rank loss of the optical path Hessian at a simple fold."""

from fractions import Fraction as Q

from exact import I, SingularMatrix, inverse, krawczyk
from optics import FOLD, T0, H, dot, focused, geometry, physical, sub


def fermat_hessian(point):
    """Differentiate the three segment lengths twice in (x,y,u,v)."""
    points, _ = geometry(point, T0, H, Q(1))
    x, y, u, v = point
    if y or v:
        raise ValueError("expected a meridional path")
    d = 1+u*u
    zero = [0, 0, 0]
    dp = [[1, 0, x/2], [0, 1, y/2], zero, zero]
    dq = [zero, zero, [2*(1-u*u)/d**2, 0, -4*u/d**2], [0, 2/d, 0]]
    ddp = {(0, 0): [0, 0, Q(1, 2)], (1, 1): [0, 0, Q(1, 2)]}
    ddq = {
        (2, 2): [4*u*(u*u-3)/d**3, 0, 4*(3*u*u-1)/d**3],
        (2, 3): [0, -4*u/d**2, 0],
        (3, 2): [0, -4*u/d**2, 0],
        (3, 3): [-4*u/d**2, 0, -4/d**2],
    }
    first = [[zero]*4, dp, dq, [zero]*4]
    second = [{}, ddp, ddq, {}]
    grad = [Q(0)]*4
    hessian = [[Q(0)]*4 for _ in range(4)]
    for k, length in enumerate((1+x*x/4, points[2][2]-points[1][2], Q(6, 13))):
        a = sub(points[k+1], points[k])
        if length <= 0 or dot(a, a) != length**2:
            raise ValueError("incorrect optical distance")
        da = [sub(b, c) for b, c in zip(first[k+1], first[k])]
        for i in range(4):
            grad[i] += dot(a, da[i])/length
            for j in range(4):
                dda = sub(second[k+1].get((i, j), zero), second[k].get((i, j), zero))
                hessian[i][j] += ((dot(da[i], da[j])+dot(a, dda))/length
                                  - dot(a, da[i])*dot(a, da[j])/length**3)
    if any(grad):
        raise ValueError("path is not stationary")
    return hessian


def check():
    u = FOLD
    point = [2*u/(1+u*u), Q(0), u, Q(0)]
    if not physical(list(map(I, point)), T0, H, Q(1)):
        raise ValueError("fold must face the incident ray")
    values, jac = focused(point, T0, H)
    hessian = fermat_hessian(point)
    tangent = [2*(1-u*u)/(1+u*u)**2, 0, 1, 0]
    if any(values) or any(dot(row, tangent) for row in jac+hessian):
        raise ValueError("missing caustic null direction")
    # A nonsingular principal minor gives the matching rank lower bound.
    indices = (0, 1, 3)
    inverse([[hessian[i][j] for j in indices] for i in indices])
    fuu = 12*T0*(1-u*u) - 6*(4*H+2)*u
    ft = -1+6*u*u-u**4
    if fuu >= 0 or ft >= 0:
        raise ValueError("expected a transverse quadratic fold")
    try:
        krawczyk(lambda p: focused(p, T0, H), point, Q(1, 10**10))
    except SingularMatrix:
        pass
    else:
        raise ValueError("accepted a singular ray")
    return {"hessian_rank": 3, "null_vector": list(map(str, tangent)),
            "f_uu": str(fuu), "f_t": str(ft), "inclusion": "singular midpoint"}
