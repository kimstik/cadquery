"""Check positive-area XY hulls without sampling the boundary.

Inputs: (x1,y1,x2,y2) for a segment or (cx,cy,r,start,signed_sweep)
for an arc in degrees. Positive sweeps are counterclockwise.
"""

import json
import signal
from cmath import phase, rect
from collections import Counter
from itertools import combinations, permutations
from math import acos, degrees, pi, radians, tau
from random import Random
from time import monotonic

from cadquery import Edge, Face, Wire
from cadquery.hull import find_hull


def xy(z):
    return z.real, z.imag, 0


def vec(p):
    return complex(p.x, p.y)


def build(spec):
    x, y, *rest = spec
    if len(spec) == 4:
        return Edge.makeLine((x, y, 0), (*rest, 0))
    r, a, w = rest
    if abs(w) == 360:
        return Edge.makeCircle(r, (x, y, 0), (0, 0, 1 if w > 0 else -1))
    if w > 0:
        return Edge.makeCircle(r, (x, y, 0), angle1=a, angle2=a + w)
    return Edge.makeThreePointArc(*(xy(complex(x, y) + rect(r, radians(t))) for t in (a, a + w / 2, a + w)))


def measure(edge):
    if edge.geomType() == 'LINE':
        p, q = edge.startPoint(), edge.endPoint()
        return p.x, p.y, q.x, q.y
    assert edge.geomType() == 'CIRCLE', edge.geomType()
    c, r = vec(edge.arcCenter()), edge.radius()
    mid = phase(vec(edge.positionAt(sum(edge.bounds()) / 2, mode="parameter")) - c)
    w = edge.Length() / r
    return c.real, c.imag, r, degrees(mid - w / 2), degrees(w)


def candidates(specs):
    # h(u) = max(c.u + r). A line uses just its endpoints. A circular
    # interior maximum is possible exactly where the radial normal is u.
    for spec in specs:
        x, y, *rest = spec
        c = complex(x, y)
        if len(spec) == 4:
            yield c, 0, 0, tau
            yield complex(*rest), 0, 0, tau
        else:
            r, a, w = rest
            if abs(w) >= 360 - 1e-10:
                yield c, r, 0, tau
            else:
                lo, hi = sorted((radians(a), radians(a + w)))
                yield c, r, lo % tau, hi - lo
                for t in (lo, hi):
                    yield c + rect(r, t), 0, 0, tau


def partition(specs):
    # Split at domain endpoints and all pairwise equalities. On an open
    # cell there are no order changes. Ties everywhere use the same h.
    cs = list(dict.fromkeys(candidates(specs)))
    events = {0.0, tau}
    for c, r, lo, width in cs:
        if width < tau:
            events.update((lo, (lo + width) % tau))
    for (c, r, *_), (d, s, *_) in combinations(cs, 2):
        delta = c - d
        if delta and abs(s - r) <= abs(delta):
            a = acos((s - r) / abs(delta))
            events.update(((phase(delta) + a) % tau, (phase(delta) - a) % tau))
    cuts = sorted(events)
    cells = []
    for lo, hi in zip(cuts, cuts[1:]):
        mid = (lo + hi) / 2
        u = rect(1, -mid)
        _, c, r = max((((c * u).real + r, c, r) for c, r, a, w in cs if (mid - a) % tau <= w), key=lambda v: v[0])
        if cells and cells[-1][2:] == (c, r):
            cells[-1] = cells[-1][0], hi, c, r
        else:
            cells.append((lo, hi, c, r))
    return cells


def integrals(cells):
    # Integrate h and (h^2 - h'^2)/2 for perimeter and area. h is
    # continuous even at changes of maximizer; h' need only exist a.e.
    length = area = 0
    for lo, hi, c, r in cells:
        a, b = c * rect(1, -lo), c * rect(1, -hi)
        length += r * (hi - lo) + a.imag - b.imag
        area += r * r * (hi - lo) + (2 * r + a.real) * a.imag - (2 * r + b.real) * b.imag
    return length, area / 2


def worst_gap(ref, out):
    # On each common interval the signed gap has the form A.cos + B.sin
    # + C. Its extreme is at a cell boundary or one of two stationary normals.
    worst = (0, 0, 0, 0)
    for l, h, c, r in ref:
        for a, b, d, s in out:
            lo, hi = max(l, a), min(h, b)
            if hi < lo:
                continue
            t = phase(c - d)
            for v in (lo, hi, t % tau, (t + pi) % tau):
                if lo <= v <= hi:
                    u = rect(1, -v)
                    x, y = (c * u).real + r, (d * u).real + s
                    worst = max(worst, (abs(x - y), degrees(v), x, y))
    return worst


def designs():
    # Ordered families isolate a new kind of tie, invisible fragment or gap.
    unit = (0, 0, 1, 0, 360)
    big = (0, 0, 3, 0, 360)
    north = (0, 0, 1, 0, 180)
    x = (-2, 0, 2, 0)
    square = ((-3, -3, 3, -3), (3, 3, -3, 3))
    yield 'diameter', (north, x)
    yield 'split', (north, (0, 0, 1, 180, 180))
    yield 'opposite', (north, (0, 0, 1, 180, -180))
    yield 'overlap', ((0, 0, 2, 60, 180), (0, 0, 2, 150, 180))
    yield 'arc-gap', ((0, 0, 2, 315, 90), (0, 0, 2, 135, 90))
    yield 'major-gap', ((0, 0, 2, 45, 270), (0, 0, 2, 340, 40))
    yield 'circle-arc', (unit, north)
    yield 'circle-duplicate', (unit, unit)
    yield 'circle-inverted', (unit, (0, 0, 1, 0, -360))
    yield 'circle-hole', (unit, big)
    yield 'line-hole', (big, x)
    yield 'arc-hole', (big, north)
    yield 'square-hole', (*square, unit)
    yield 'square-inscribed', (*square, big)
    yield 'square-arc', (*square, (0, 0, 3, 270, 225))
    yield 'square-pierced', (*square, (0, 0, 4, 0, 360))
    yield 'endpoint-tangent', (unit, (0, 1, 2, 1))
    yield 'endpoint-chord', (unit, (0, 1, 1, 0))
    yield 'endpoint-radial', (unit, (1, 0, 2, 0))
    yield 'endpoint-start', (north, (1, 0, 1, 2))
    yield 'endpoint-end', (north, (-1, 0, -1, -2))
    yield 'triple-flat', (unit, (-2, 1, 2, 1))
    yield 'triple-slope', ((0, 0, 5, 0, 360), (-1, 7, 7, 1))
    yield 'internal-tangent', (big, (2, 0, 1, 0, 360))
    yield 'external-tangent', (unit, (2, 0, 1, 0, 360))
    yield 'concentric-shift', (unit, (0, 0, 2, -45, 90))
    yield 'equal-projection', (unit, (3, 0, 1, 0, 360), (6, 0, 1, 0, 360))
    yield 'cotangent', (unit, (4, -1, 2, 0, 360), (8, 0, 1, 0, 360))
    yield 'inner-touch', (big, (0, 2, 1, 0, 180), (-2, 3, 2, 3))
    yield 'two-slits', ((0, 0, 2, 45, 90), (0, 0, 2, 225, 90), (0, 0, 1.8, 0, 360))
    yield 'kissing-gap', (north, (2, 0, 1, 180, 180), x)
    yield 'clipped', ((0, 0, 5, 37, 300), (4, 0, 2, 70, 220))
    yield 'inner-chord', (big, (-3, 0, 3, 0), (0, -3, 0, 3))
    yield 'sloped-touch', ((0, 0, 5, 0, 360), (3, 4, 1, 0, 360), (3, 4, 7, 1))
    yield 'symmetric', ((0, 0, 2, 10, 160), (0, 0, 2, 190, 160), x)
    yield 'tie-diamond', ((-3, 0, 3, 0), (0, -3, 0, 3), unit)
    yield 'same-start', ((1, 0, 1, 180, 180), (-1, 0, 1, 0, 180), (0, 1, 1, 270, 180))
    yield 'two-lobes', (unit, (-4, 0, 4, 0), (-2, 0, 2, 0))
    yield 'thin-caps', (unit, (-1.0001, 0, 1.0001, 0))
    yield 'dual-contact', (unit, (-1, 1, 1, 1), (-1, -1, 1, -1))
    yield 'four-holes', (big, unit, north, x, (0, 0, 2, 0, 360))


def stress():
    # The cap above a segment remains eps deep as its normal interval
    # shrinks to 2*eps/span. Omitting it loses eps in support at the top.
    for radius in (1, 100):
        outer = (0, 0, radius, 0, 360)
        for eps in (0.1, 0.001, 0.00001, 0.000002):
            for span in (10, 100, 1000, 10000):
                if span <= radius:
                    continue
                for theta in (0, pi / 3, pi / 2, pi):
                    u = rect(1, theta)
                    a, b = u * (radius - eps + span * 1j), u * (radius - eps - span * 1j)
                    side = (a.real, a.imag, b.real, b.imag)
                    yield 'cap', (outer, side)
                    yield 'cap-reverse', (side, outer)
                    a, b = a - u, b - u
                    yield 'cap-disks', (outer, (a.real, a.imag, 1, 0, 360), (b.real, b.imag, 1, 0, 360))
                    yield 'cap-middle', (outer, (-span, -eps, radius, 0, 360), (span, -eps, radius, 0, 360))
            for theta in (0, pi / 3, pi / 2, pi):
                d = rect(eps, theta)
                yield 'close-disks', (outer, (d.real, d.imag, radius, 0, 360))
                yield 'close-arcs', ((0, 0, radius, 0, 180), (d.real, d.imag, radius, 90, 180))
                yield 'tiny-gap', ((0, 0, radius, 0, 360 - degrees(eps / radius)), (0, 0, 0.25, 0))
                yield 'short-edge', (outer, (radius, 0, radius + eps, eps))


def cases():
    for tag, specs in designs():
        for perm in dict.fromkeys(permutations(specs)) if len(specs) <= 3 else [specs, specs[::-1]]:
            yield tag, perm
    # Controlled two-object sweeps: put a chord through the carrier circle,
    # on its upper tangent, beyond the tangent, or just to one side.
    for start in range(0, 360, 45):
        for sweep in (45, 90, 180, 270, 315, -90, -225, 360):
            arc = (0, 0, 1, start, sweep)
            for segment in ((-2, 0, 2, 0), (-2, 1, 2, 1), (0, 1, 2, 1), (1, 0, 1, 1), (0, 0, 2, 2), (0, 2, 3, 2)):
                yield 'arc-line', (arc, segment)
            for other in ((0, 0, 1, 0, 90), (0, 0, 0.8, 0, 360), (1, 0, 1, 0, 180), (2, 0, 1, 90, 270), (1, 0, 2, 0, 360)):
                yield 'arc-arc', (other, arc)
    # Perturb exact support ties by a nonzero, CAD-resolvable offset.
    for eps in (0, 0.0001, -0.0001, 0.01, -0.01):
        for angle in (0, 30, 90, 135, 180, 240, 270, 315):
            u = rect(1, radians(angle))
            a, b = u * (1 + eps + 2j), u * (1 + eps - 2j)
            yield 'rotated-tangent', ((0, 0, 1, 0, 360), (a.real, a.imag, b.real, b.imag))
            c = u * (1 + eps)
            yield 'rotated-nested', ((c.real, c.imag, 1, 0, 360), (0, 0, 2, 0, 360))
    rng = Random(2161)
    for grid in (True, False):
        for i in range(180):
            coord = (lambda: rng.randint(-3, 3)) if grid else (lambda: rng.uniform(-3, 3))
            specs = []
            for j in range(2 + i % 5):
                x, y = coord(), coord()
                if j == 1 or (j and rng.random() < 0.35):
                    p, q = coord(), coord()
                    if (p, q) == (x, y):
                        p += 1
                    specs.append((x, y, p, q))
                elif grid:
                    specs.append((x, y, rng.randint(1, 3), rng.randrange(0, 360, 45), rng.choice([-180, 45, 90, 180, 270, 360])))
                else:
                    specs.append((x, y, rng.uniform(0.5, 3), rng.uniform(0, 360), rng.uniform(15, 355)))
            yield 'grid-mix' if grid else 'free-mix', tuple(specs)


class Deadline(BaseException):
    pass


def interrupt(*_):
    raise Deadline()


def inspect(specs, ref, length, area):
    edges = [build(spec) for spec in specs]
    actual_input = partition([measure(e) for e in edges])
    assert worst_gap(ref, actual_input)[0] < 1e-8, (specs, worst_gap(ref, actual_input))
    try:
        wire = find_hull(edges)
    except Exception as err:
        return {'result': 'raise-' + type(err).__name__, 'error': str(err)[:160]}
    if not isinstance(wire, Wire):
        return {'result': 'wrong-type', 'type': type(wire).__name__}
    if wire.wrapped.IsNull():
        return {'result': 'null'}
    result = {'found_L': wire.Length()}
    try:
        output = wire.Edges()
        result.update(closed=wire.IsClosed(), valid=wire.isValid(), count=len(output), traversed=len(list(wire)))
        if not output:
            return dict(result, result='empty')
        geom = [measure(e) for e in output]
        gap, angle, before, after = worst_gap(ref, partition(geom))
        result.update(worst=gap, angle=angle, expected_h=before, found_h=after, found_L=wire.Length())
        if not result['closed']:
            status = 'open'
        elif not result['valid'] or result['traversed'] != len(output) or len(wire.Vertices()) != len(output):
            status = 'topology'
        else:
            f = Face.makeFromWires(wire)
            result.update(found_A=f.Area(), face_valid=f.isValid())
            if not result['face_valid']:
                status = 'invalid-face'
            elif gap > 1e-6:
                status = 'under' if before > after else 'over'
            elif abs(area - result['found_A']) > 1e-6 * length:
                status = 'area'
            elif abs(length - result['found_L']) > 1e-6 * max(1, length):
                status = 'length'
            else:
                return {'result': 'ok', 'worst': gap}
        return dict(result, result=status, output=geom)
    except Exception as err:
        return dict(result, result='wire-' + type(err).__name__, error=str(err)[:160])


def check(specs):
    ref = partition(specs)
    length, area = integrals(ref)
    if area <= 1e-6:
        return {'result': 'excluded'}
    signal.setitimer(signal.ITIMER_REAL, 1.0)
    try:
        out = inspect(specs, ref, length, area)
    except Deadline:
        out = {'result': 'timeout'}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return dict(out, input=specs, expected_L=length, expected_A=area)


def main():
    # Cross-check closed forms for a disk, stadium, half disk, rectangle.
    for specs, l, a in [
        ([(0, 0, 3, 0, 360)], 6 * pi, 9 * pi),
        ([(0, 1, 1, 0, 360), (3, 1, 1, 0, 360)], 6 + tau, 6 + pi),
        ([(2, -1, 1, 180, -180)], 2 + pi, pi / 2),
        ([(-3, -2, 3, -2), (-3, 2, 3, 2)], 20, 24),
    ]:
        ll, aa = integrals(partition(specs))
        assert max(abs(l - ll), abs(a - aa)) < 1e-10, (specs, l, a, ll, aa)
    signal.signal(signal.SIGALRM, interrupt)
    start = monotonic()
    totals = Counter()
    groups = {}
    rows = []
    examples = {}
    tags = set()
    seen = set()
    planned = list(stress()) + list(cases())
    for r in (1, 10, 100, 1000):
        for delta in (0.01, 0.001, 0.0001, 0.00005, 0.00002, 0.00001, 0.000002):
            pair = ((0, 0, r, 0, 180), (0, delta, r, 90, 180))
            for specs in (pair, pair[::-1]):
                planned.append(('axial', specs))
    print('Generated', len(planned), 'cases')
    for tag, specs in planned:
        if specs in seen:
            continue
        if monotonic() - start > 360 or totals['timeout'] >= 12:
            print('Budget reached')
            break
        seen.add(specs)
        row = check(specs)
        kind = row['result']
        if tag == 'axial':
            print('AXIS', specs, kind, row.get('expected_A'))
        totals[kind] += 1
        groups.setdefault(tag, Counter())[kind] += 1
        rows.append(dict(row, tag=tag))
        if kind not in ('ok', 'excluded'):
            sig = (tag, kind)
            if sig not in tags:
                print('FIRST', tag, json.dumps(row))
                tags.add(sig)
            category = 'lines' if all(len(s) == 4 for s in specs) else 'curves' if all(len(s) == 5 for s in specs) else 'mixed'
            key = category + '/' + kind
            if key not in examples or len(examples[key]['input']) > len(specs):
                examples[key] = row
        if len(rows) % 100 == 0:
            print('After', len(rows), round(monotonic() - start, 1), 's', dict(totals))
            with open('hull_results.json', 'w') as f:
                json.dump(rows, f)
    print('TOTAL', dict(totals), 'tested', len(rows), 'unique ordered configurations')
    print('MAX PASS GAP', max((r['worst'] for r in rows if r['result'] == 'ok'), default=None))
    for tag, counts in groups.items():
        print('GROUP', tag, dict(counts))
    # Check all proper positive-area subsets of one shortest witness per kind.
    for key, example in examples.items():
        if monotonic() - start > 410:
            break
        parts = example['input']
        for i in range(1, len(parts)):
            smaller = [check(sub) for sub in combinations(parts, i)]
            same = [r for r in smaller if r['result'] == example['result']]
            if same:
                example = same[0]
                break
        print('SMALL', key, json.dumps(example))
    with open('hull_results.json', 'w') as f:
        json.dump(rows, f)
    print('Elapsed', round(monotonic() - start, 2), 's')


if __name__ == '__main__':
    main()
