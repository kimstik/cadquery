"""Exact real obligations for oriented tangent selection in cadquery/hull.py.

Prediction: A=(0,r;r), B=(d,r;r), C=(d,r+h;r+h) with B before C
in the entity list yields A->B->A, not A->C->A. B is contained in C.
The exact model excludes tolerances except in the tangent-existence guard.
"""

from z3 import And, Not, Or, Reals, SolverFor, is_true, sat, simplify, unsat


results = []


def check(name, assumptions, claim):
    s = SolverFor("QF_NRA")
    s.set(timeout=5000)
    s.add(*assumptions)
    assert s.check() == sat, (name, "empty or unresolved assumptions", s.reason_unknown())
    s.reset()
    s.set(timeout=5000)
    s.add(simplify(And(*assumptions, Not(claim)), som=True))
    status = s.check()
    print(name, status, flush=True)
    assert status == unsat, (name, s.model() if status == sat else s.reason_unknown())
    results.append(name)


def identity(name, *equations):
    # Expand differences to polynomial normal form instead of searching for roots.
    for lhs, rhs in equations:
        remainder = simplify(lhs - rhs, som=True)
        assert is_true(simplify(remainder == 0)), (name, remainder)
    print(name, "identical", flush=True)
    results.append(name)


def oriented_tangent():
    # For any unit outward normal N=(u,v), the displacement of contacts is
    # t*(-v,u), t >= 0. Add k*N (k = r1-r2) to recover center displacement.
    k, t, u, v = Reals("k t u v")
    x, y = k*u - t*v, k*v + t*u
    norm = k*k + t*t
    identity("every directed support satisfies arc_arc numerators and length",
             (x*x+y*y, norm*(u*u+v*v)), (k*x+t*y, norm*u), (k*y-t*x, norm*v))
    # Thus q = k^2 + t^2 for unit N.
    q, x, y = Reals("q x y")
    check("nested or internally tangent circles have no positive bridge",
          [q == norm, q <= k*k], And(q == k*k, t == 0))
    # Conversely, clear the positive denominator q; t=sqrt(q-k^2) makes
    # q-norm zero, so both components agree and (nx,ny)/q is unit length.
    q = x*x + y*y
    nx, ny = k*x + t*y, k*y - t*x
    identity("arc_arc yields a unit outward normal and a forward bridge",
             (nx*nx+ny*ny, q*norm), (q*x-k*nx+t*ny, x*(q-norm)), (q*y-k*ny-t*nx, y*(q-norm)))


def support_order():
    # Rotate coordinates so the common outward support normal is (0,-1).
    # For circles with contacts (s1,0), (s2,0), let d=s2-s1, e=r2-r1.
    # Turn the normal CCW through 2*atan(t), multiplying supports by 1+t^2.
    d, e, t = Reals("advance radius_diff half_angle_tangent")
    den = 1+t*t
    nx, ny = 2*t, t*t-1
    gain = d*nx + e*ny + e*den
    identity("exact right support difference at a tie", (nx*nx+ny*ny, den*den), (gain, 2*t*(d+e*t)))
    check("larger radius wins every positive turn at equal contacts",
          [d == 0, e > 0, t > 0], gain > 0)
    check("farther contact wins a sufficiently small positive turn",
          [d > 0, t > 0, Or(e >= 0, t*(-e) < d)], gain > 0)


def contact_tie():
    r, d, h, eps = Reals("radius distance excess eps")
    domain = [eps >= 0, r > eps, h > eps, d > h + eps]
    # A=(0,r;r), B=(d,r;r), C=(d,r+h;r+h). All bottoms have y=0.
    circles = [(0, r, r), (d, r, r), (d, r + h, r + h)]

    def forward(i, j):
        x0, y0, r0 = circles[i]
        x1, y1, r1 = circles[j]
        x, y, k = x1 - x0, y1 - y0, r0 - r1
        q = x * x + y * y
        # For these pairs the positive bridge length is exactly d.
        nx, ny = k * x + d * y, k * y - d * x
        bridge = And(q > (k + eps) ** 2, q > (k - eps) ** 2, d * d == q - k * k)
        return bridge, q * x - k * nx, q * y - k * ny

    ab, ac, ba, ca = (forward(i, j) for i, j in [(0, 1), (0, 2), (1, 0), (2, 0)])
    check("AB and AC both exist and point exactly east", domain,
          And(ab[0], ac[0], ab[1] > 0, ac[1] > 0, ab[2] == 0, ac[2] == 0))
    check("BA points west, CA southwest", domain,
          And(ba[0], ca[0], ba[1] < 0, ba[2] == 0, ca[1] < 0, ca[2] < 0))
    x, y = Reals("relative_x py")
    check("B is contained in C, with a unique common point", domain + [x*x + (y-r)**2 <= r*r],
          Or(x*x + (y-r-h)**2 < (r+h)**2, And(x == 0, y == 0)))
    check("BC rejected, but C protrudes beyond both AB supports", domain,
          And(h*h <= (h+eps)**2, 2*(r+h) > 2*r + eps))


def verify():
    oriented_tangent()
    support_order()
    contact_tie()
    return results
