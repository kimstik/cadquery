"""Check equivalent XY hulls through the real modeling APIs.

Predictions before dispatch:
- Nearly closed line polygons can retain a sub-Confusion closing segment:
  the no-circle branch deduplicates coordinates exactly.
- A low, shared tangent split into more contacts may cross zero before the
  start entity. March accepts a wrapped tangent only back to the start.
- Moving contacts far from the origin can perturb tangent angles beyond TOL
  even when their position errors are much smaller than Confusion.
"""

from collections import Counter
import json
from math import acos, cos, hypot, pi, radians, sin, sqrt, tau
from pathlib import Path
import signal
import subprocess
from types import ModuleType

import cadquery as cq
from cadquery import hull

old = ModuleType('cadquery.previous_hull')
old.__package__ = 'cadquery'
source = subprocess.check_output(['git', 'show', 'bdb3e02:cadquery/hull.py'])
exec(compile(source, 'previous_hull.py', 'exec'), old.__dict__)
line = cq.Edge.makeLine
arc = cq.Edge.makeCircle
three = cq.Edge.makeThreePointArc
Z = (0, 0, 1)
O = (0, 0, 0)


def stadium():
    return [arc(2, (x, 0)) for x in (-1, 1)]


def caps():
    return [arc(2, (-1, 0), angle1=90, angle2=270), arc(2, (1, 0), angle1=270, angle2=90)]


def split_caps():
    return [cq.Sketch().arc((x, 0), 2, a, da)._edges[0] for x, a, da in (
        (-1, 90, 60), (-1, 270, -120), (1, 90, -90), (1, 270, 90))]


def tris():
    return [three((-1, -2), (-3, 0), (-1, 2)), three((1, 2), (3, 0), (1, -2))]


def split_bottom():
    return caps() + [line((a, -2), (b, -2)) for a, b in ((-1, 0), (0, 1))]


def ring():
    return cq.Sketch().circle(2).circle(1, mode='s')


def rounded():
    return cq.Sketch().rect(8, 4).vertices().fillet(1).reset()


def half():
    return cq.Sketch().circle(2).push([(0, 1)]).rect(5, 2, mode='i').reset()


def polygon(fuzzy, split=False):
    p = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    if split:
        p.insert(3, (-0.5, -0.5))
    p.append((cos(tau), sin(tau)) if fuzzy else p[0])
    return [line(a, b) for a, b in zip(p, p[1:])]


def cone():
    return [arc(2), line((4, -2), (0, 0))]


def models():
    # The convex envelope of two disks is unchanged by a fuse or by filling
    # the bridge between them. A hole or a cut strictly inside is immaterial.
    for name, build in [
        ('disks', stadium), ('caps', caps), ('split-caps', split_caps),
        ('3pt-caps', tris), ('split-base', split_bottom),
        ('slot', lambda: cq.Sketch().slot(2, 4)),
        ('fuse', lambda: cq.Sketch().push([(-1, 0), (1, 0)]).circle(2).reset()),
        ('slot-hole', lambda: cq.Sketch().slot(2, 4).circle(1, mode='s')),
        ('bottom-contact', lambda: caps() + [arc(1, (0, -1))]),
        ('both-contacts', lambda: caps() + [arc(2)]),
        ('bottom-trim', lambda: caps() + [arc(1, (0, -1), angle1=270, angle2=90)]),
    ]:
        yield name, build, 8 + 4 * pi, 4 + 4 * pi
    for name, build in [
        ('corners', lambda: [arc(1, (x, y)) for x in (-3, 3) for y in (-1, 1)]),
        ('fillet', rounded), ('fillet-hole', lambda: rounded().circle(1, mode='s')),
        ('fillet-slot', lambda: rounded().slot(4, 1, mode='s')),
        ('fillet-notch', lambda: rounded().push([(0, -2)]).circle(1, mode='s').reset()),
    ]:
        yield name, build, 28 + pi, 16 + tau
    for name, build in [
        ('clip', half), ('semi', lambda: [arc(2, angle1=0, angle2=180)]),
        ('semi-line', lambda: [three((-2, 0), (0, 2), (2, 0)), line((-2, 0), (2, 0))]),
        ('inscribed', lambda: [arc(2, angle1=0, angle2=180), arc(1, (0, 1))]),
        ('inscribed-trim', lambda: [arc(2, angle1=0, angle2=180), arc(1, (0, 1), angle1=90, angle2=270)]),
    ]:
        yield name, build, 2 * pi, 4 + 2 * pi
    yield 'ring', ring, 4 * pi, 4 * pi
    yield 'split-disk', lambda: [cq.Sketch().arc((0, 0), 2, a, 90)._edges[0] for a in (0, 90, 180, 270)], 4 * pi, 4 * pi
    yield 'diamond', lambda: polygon(False), 2, 4 * sqrt(2)
    yield 'trig-seam', lambda: polygon(True), 2, 4 * sqrt(2)
    yield 'diamond-split', lambda: polygon(False, True), 2, 4 * sqrt(2)
    # Tangents from (4, -2) to the disk have length 4; interior copies are
    # homothetic images about that point, hence cannot enlarge the hull.
    for name, build in [('cone', cone), ('nested', lambda: cone() + [arc(1, (2, -1))]),
                        ('nested-twice', lambda: cone() + [arc(1, (2, -1)), arc(0.5, (3, -1.5))])]:
        sector = 4 * (pi - acos(1 / sqrt(5)))
        yield name, build, sector + 8, sector + 8
    # A circle touching the end of the outer half circle.
    yield 'tangent', lambda: [arc(2, angle1=0, angle2=180), arc(1, (1, 0))], 2 * pi + sqrt(2) + acos(-1 / 3) / 2, 2 * pi + sqrt(8) + acos(-1 / 3)


def timeout(*args):
    raise TimeoutError('march exceeded 1 s')


signal.signal(signal.SIGALRM, timeout)


def trace(module, edges):
    steps = []
    update = module.update_hull

    def log(current, ix, entities, angles, segments, path):
        s = segments[ix]
        steps.append((type(current).__name__, type(entities[ix]).__name__, angles[ix], (s.a.x, s.a.y), (s.b.x, s.b.y)))
        if len(steps) >= 30:
            raise RuntimeError('long path')
        return update(current, ix, entities, angles, segments, path)

    module.update_hull = log
    try:
        module.find_hull(edges)
    except Exception as exc:
        steps.append(str(exc)[:120])
    finally:
        module.update_hull = update
    return steps


def compare(module, edges, scale, area, perimeter):
    phase = 'march'
    result = {}
    try:
        signal.alarm(1)
        w = module.find_hull(iter(edges))
        signal.alarm(0)
        phase = 'wire'
        result.update(closed=w.IsClosed(), wire=w.isValid(), n_edges=len(w.Edges()), length=w.Length() / scale)
        if not result['closed'] or not result['wire']:
            return dict(result, status='bad wire')
        phase = 'face'
        f = cq.Face.makeFromWires(w)
        result.update(face=f.isValid(), area=f.Area() / scale ** 2)
        if not result['face']:
            return dict(result, status='bad face')
        if abs(result['area'] - area) > 2e-6 or abs(result['length'] - perimeter) > 2e-6:
            return dict(result, status='wrong metrics')
        phase = 'containment'
        # Check every extremity and an interior point of each curved edge.
        probes = [v for e in edges for v in e.Vertices()]
        probes += [cq.Vertex.makeVertex(*e.positionAt(t).toTuple()) for e in edges if e.geomType() == 'CIRCLE' for t in (.25, .5, .75)]
        result['miss'] = max(f.distance(v) for v in probes)
        return dict(result, status='miss' if result['miss'] > 1e-6 else 'ok')
    except Exception as exc:
        return dict(result, status=phase + ':' + type(exc).__name__, message=str(exc)[:180])
    finally:
        signal.alarm(0)


def describe(e):
    p = [e.startPoint().toTuple(), e.endPoint().toTuple()]
    if e.geomType() == 'CIRCLE':
        p.extend([e.arcCenter().toTuple(), e.radius(), e.positionAt(.5).toTuple()])
    return p


def alter(edges, angle, scale, shift, flip):
    if flip:
        edges = [e.mirror('YZ').reverse() for e in reversed(edges)]
    if scale != 1:
        edges = [e.scale(scale) for e in edges]
    if angle:
        edges = [e.rotate(O, Z, angle) for e in edges]
    if shift:
        edges = [e.translate((shift, -shift, 0)) for e in edges]
    return edges


variants = [
    (0, 1, 0, False), (0, 1, 0, True), (90, 1, 0, False), (180, 1, 0, False),
    (270, 1, 0, False), (37, 1, 0, False), (53, 1, 0, True),
    (0, .01, 0, False), (37, 100, 0, False), (37, 1, 10000, False),
    (0, 1, 1000000, False), (37, 1, 1000000, False), (37, .01, 10000, False),
]
rows = []
for name, build, area, perimeter in models():
    for angle, scale, shift, flip in variants:
        row = dict(name=name, variant=[angle, scale, shift, flip], expected=[area, perimeter])
        rows.append(row)
        try:
            obj = build()
            sketch = isinstance(obj, cq.Sketch)
            if sketch:
                assert obj._faces.isValid(), 'invalid input faces'
            edges = alter(obj._faces.Edges() if sketch else obj, angle, scale, shift, flip)
            assert edges and all(e.isValid() and e.geomType() in ('CIRCLE', 'LINE') and e.Length() > 1e-6 for e in edges)
            row['input'] = len(edges)
        except Exception as exc:
            row['input_error'] = repr(exc)[:180]
            print('INPUT', row)
            continue
        for label, module in [('new', hull), ('old', old)]:
            row[label] = compare(module, edges, scale, area, perimeter)
        if row['new']['status'] != 'ok':
            print('CHECK', name, row['variant'], row['new'], 'prior', row['old']['status'])
            row['input_geometry'] = [describe(e) for e in edges]
            row['trace'] = trace(hull, edges)
        if sketch and not any((angle, shift, flip)) and scale == 1:
            try:
                signal.alarm(1)
                result = obj.hull(mode='r')._faces
                row['sketch'] = 'ok' if result.isValid() and len(result.Faces()) == 1 and abs(result.Area() - area) < 2e-6 else 'bad result'
            except Exception as exc:
                row['sketch'] = repr(exc)[:180]
            finally:
                signal.alarm(0)
            print('SKETCH', name, row['sketch'])
    Path('hull_results.json').write_text(json.dumps(rows, indent=1))

print('TOTAL', len(rows))
for label in ('new', 'old'):
    print(label, Counter(r.get(label, {}).get('status', 'input') for r in rows))
print('pairs', Counter((r['old']['status'], r['new']['status']) for r in rows if 'old' in r))
print('families', Counter(r['name'] for r in rows if 'new' in r and r['new']['status'] != 'ok'))
print('variants', Counter(tuple(r['variant']) for r in rows if 'new' in r and r['new']['status'] != 'ok'))

# Controls for the previous failures. Power-of-two scaling should retain
# the same floating point contact angles at smaller absolute offsets.
for dy in (0, sin(tau), -5e-8):
    edges = [line((1, 0), (0, 1)), line((0, -1), (1, dy))]
    for engine in (old, hull):
        print('TRIANGLE', dy, engine.__name__, [e.isValid() for e in edges], compare(engine, edges, 1, 1, 2 + 2 * sqrt(2)), trace(engine, edges))
    sketch = cq.Sketch().segment((1, 0), (0, 1)).segment((0, -1), (1, dy))
    try:
        f = sketch.hull(mode='r')._faces
        print('PUBLIC', dy, f.isValid(), f.Area())
    except Exception as exc:
        print('PUBLIC', dy, repr(exc))

for name, build, area, perimeter in models():
    if name not in ('semi', 'inscribed', 'inscribed-trim'):
        continue
    for scale, shift in [(1, 0), (1, 1000000), (1 / 64, 15625), (.01, 10000)]:
        edges = alter(build(), 37, scale, shift, False)
        print('HALF', name, scale, shift, all(e.isValid() for e in edges), compare(hull, edges, scale, area, perimeter))
        if name == 'semi':
            continue
        arcs, points = hull.convert_and_validate(edges)
        end = hull.select_lowest(arcs, points)
        print('CANDIDATES', name, scale, shift, [(type(e).__name__, hull.get_angle(end, e)[0]) for e in arcs + points])
        print('STEPS', trace(hull, edges))
        sketch = cq.Sketch()
        for e in edges:
            sketch.edge(e)
        try:
            f = sketch.hull(mode='r')._faces
            print('PUBLIC', name, scale, shift, f.isValid(), f.Area() / scale ** 2)
        except Exception as exc:
            print('PUBLIC', name, scale, shift, repr(exc))
