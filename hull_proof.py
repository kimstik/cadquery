"""Exact real obligations for oriented tangent selection in cadquery/hull.py.

Prediction: A=(0,r;r), B=(d,r;r), C=(d,r+h;r+h) with B before C
in the entity list yields A->B->A, not A->C->A. B is contained in C.
The exact model excludes tolerances except in the tangent-existence guard.
"""

from z3 import And, Not, Or, Reals, SolverFor, sat, unsat


results = []


def check(name, assumptions, claim):
    s = SolverFor("QF_NRA")
    s.set(timeout=5000)
    s.add(*assumptions)
    assert s.check() == sat, (name, "empty or unresolved assumptions", s.reason_unknown())
    s.add(Not(claim))
    status = s.check()
    print(name, status, flush=True)
    assert status == unsat, (name, s.model() if status == sat else s.reason_unknown())
    results.append(name)


def oriented_tangent():
    # D=(x,y) from center 1 to center 2, k=r1-r2, outward normal N=(u,v).
    # The oriented contact displacement must equal t*(-v,u) with t >= 0.
    x, y, k, t, u, v = Reals("x y k t u v")
    q = x * x + y * y
    tangent = [u * u + v * v == 1, x - k * u == -t * v, y - k * v == t * u, t >= 0]
    nx, ny = k * x + t * y, k * y - t * x
    check("every directed support satisfies arc_arc numerators and length", tangent,
          And(t * t == q - k * k, q * u == nx, q * v == ny))
    check("nested or internally tangent circles have no positive bridge", tangent + [q <= k * k],
          And(q == k * k, t == 0, x == k * u, y == k * v))
    # Conversely, clear the positive denominator q from the implementation.
    check("arc_arc yields a unit outward normal and a forward bridge",
          [q > k * k, t > 0, t * t == q - k * k],
          And(nx * nx + ny * ny == q * q, q * x - k * nx == -t * ny, q * y - k * ny == t * nx))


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
    x, y = Reals("px py")
    check("B is contained in C, with a unique common point", domain + [(x-d)**2 + (y-r)**2 <= r*r],
          Or((x-d)**2 + (y-r-h)**2 < (r+h)**2, And(x == d, y == 0)))
    check("BC rejected, but C protrudes beyond both AB supports", domain,
          And(h*h <= (h+eps)**2, 2*(r+h) > 2*r + eps))


def verify():
    oriented_tangent()
    contact_tie()
    return results
