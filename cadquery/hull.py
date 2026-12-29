"""Convex hull of line segments and circular arcs in the XY plane."""

from dataclasses import dataclass
from math import atan2, cos, degrees, hypot, pi, sin, sqrt, tau
from typing import Iterable, List, Tuple

from OCP.Precision import Precision

from .occ_impl.shapes import Edge, Wire, wire


EPS = Precision.Confusion_s()


@dataclass(frozen=True)
class Point:

    x: float
    y: float

    def offset(self, r: float, angle: float) -> "Point":

        return Point(self.x + r * cos(angle), self.y + r * sin(angle))


@dataclass
class Arc:

    c: Point
    r: float
    a1: float
    a2: float

    @property
    def s(self) -> Point:
        return self.c.offset(self.r, self.a1)

    @property
    def e(self) -> Point:
        return self.c.offset(self.r, self.a2)


def convert_and_validate(edges: Iterable[Edge]) -> Tuple[List[Arc], List[Point]]:

    arcs = []
    points = set()

    for e in edges:
        gt = e.geomType()

        if gt == "LINE":
            for v in (e.startPoint(), e.endPoint()):
                points.add(Point(v.x, v.y))

        elif gt == "CIRCLE":
            curve = e._geomAdaptor()
            circle = curve.Circle()
            c = circle.Location()
            first, last = curve.FirstParameter(), curve.LastParameter()

            # Express the CCW span in world angles, independent of the local axes.
            axis = circle.Position()
            x = axis.XDirection()
            a1 = atan2(x.Y(), x.X()) + (first if axis.Direction().Z() > 0 else -last)
            span = tau if e.IsClosed() else last - first
            arcs.append(Arc(Point(c.X(), c.Y()), circle.Radius(), a1, a1 + span))

        else:
            raise ValueError(f"Unsupported geometry {gt}")

    return arcs, list(points)


# For outward unit normal n the support is c.n + r. A point has radius zero.
# Store each interval by its upper angle. The first starts at 0, the last ends at tau.
Support = Tuple[Point, float]
Envelope = List[Tuple[float, Support]]


def arc_envelope(a: Arc) -> Envelope:

    if a.a2 - a.a1 >= tau:
        return [(tau, (a.c, a.r))]

    # Outside the arc, support switches endpoints halfway across the gap.
    mid = (a.a1 + a.a2) / 2 + pi
    spans = [
        (a.a1 % tau, (a.s, 0.0)),
        (a.a2 % tau, (a.c, a.r)),
        (mid % tau, (a.e, 0.0)),
    ]
    spans.sort(key=lambda s: s[0])
    spans.append((tau, spans[0][1]))

    return [(end, s) for end, s in spans if end > 0]


def merge(left: Envelope, right: Envelope) -> Envelope:
    """Take the larger support on each interval of common normals."""

    result: Envelope = []

    def add(end: float, support: Support):
        if result and result[-1][1] == support:
            result[-1] = end, support
        else:
            result.append((end, support))

    i = j = 0
    lo = 0.0
    while i < len(left) and j < len(right):
        l, a = left[i]
        r, b = right[j]
        hi = min(l, r)
        (p, r1), (q, r2) = a, b
        dx, dy, dr = q.x - p.x, q.y - p.y, r1 - r2
        d = hypot(dx, dy)

        if d <= abs(dr):
            add(hi, a if dr >= 0 else b)
        else:
            # The two common tangent normals solve dx*cos(t) + dy*sin(t) = dr.
            # b wins counterclockwise from the first normal to the second.
            length = sqrt((d - dr) * (d + dr))
            start = atan2(dr * dy - length * dx, dr * dx + length * dy) % tau
            stop = atan2(dr * dy + length * dx, dr * dx - length * dy) % tau
            if start > stop:
                start, stop, a, b = stop, start, b, a

            if lo < start:
                add(min(start, hi), a)
            if max(lo, start) < min(hi, stop):
                add(min(hi, stop), b)
            if hi > stop:
                add(hi, a)

        if l == hi:
            i += 1
        if r == hi:
            j += 1
        lo = hi

    return result


def finalize_hull(hull: Envelope) -> Wire:

    edges = []

    def connect(p: Point, q: Point):
        if hypot(q.x - p.x, q.y - p.y) > EPS:
            edges.append(Edge.makeLine((p.x, p.y), (q.x, q.y)))

    # Join the two parts of an arc crossing the angle seam.
    lo = 0.0
    if len(hull) > 1 and hull[0][1] == hull[-1][1]:
        hull.pop()
        lo = hull[-1][0] - tau

    p, r = hull[-1][1]
    previous = p.offset(r, lo)
    for hi, (c, r) in hull:
        start, end = c.offset(r, lo), c.offset(r, hi)
        connect(previous, start)
        if r:
            # OCCT adds a full turn to very short arcs. Keep a resolvable chord.
            if hi - lo <= Precision.PConfusion_s():
                connect(start, end)
            elif r * (hi - lo) > EPS:
                edges.append(
                    Edge.makeCircle(
                        r, (c.x, c.y), angle1=degrees(lo), angle2=degrees(hi)
                    )
                )
        previous, lo = end, hi

    if not edges:
        raise ValueError("Hull could not be closed")

    return wire(*edges)


def find_hull(edges: Iterable[Edge]) -> Wire:

    arcs, points = convert_and_validate(edges)
    hulls = [arc_envelope(a) for a in arcs]
    hulls.extend([[(tau, (p, 0.0))] for p in points])
    if not hulls:
        raise ValueError("No entities specified")

    # Each merge traces one turn of the normal, even for coincident tangents.
    while len(hulls) > 1:
        hulls = [merge(a, b) for a, b in zip(hulls[::2], hulls[1::2])] + hulls[
            len(hulls) // 2 * 2 :
        ]

    return finalize_hull(hulls[0])
