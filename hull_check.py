"""Replay near-contact hulls. Compare the wire before and after face construction."""
import itertools
import json
import math
import subprocess
import types
from pathlib import Path

import cadquery as cq
from cadquery import hull
import support_check as oracle
from OCP.Precision import Precision


def revision(ref):
    src = subprocess.check_output(['git', 'show', ref + ':cadquery/hull.py'])
    m = types.ModuleType('cadquery.hull_' + ref)
    m.__package__ = 'cadquery'
    exec(compile(src, ref + '_hull.py', 'exec'), vars(m))
    return m


def circle(r, x=0, y=0, a=0, b=360):
    if b - a == 360:
        return cq.Edge.makeCircle(r, (x, y, 0))
    return cq.Edge.makeCircle(r, (x, y, 0), angle1=a, angle2=b)


def cases():
    e = hull.EPS
    yield 'bottom_a', [circle(1), circle(1 - 2*e, 0.9*e, -2.9*e)]
    yield 'bottom_b', [circle(1), circle(1.000001, 9e-8, 1.099e-6)]
    yield 'radial', [circle(2), circle(1, -1e-4, -1)]
    for shift in (5e-10, 0, 2e-9):
        yield 'switch_' + str(shift), [circle(3, 0, 0, 0, 90),
                circle(3, 0, 0.0008, 270, shift), circle(1, 2, 0.0004)]
    r = 1e6
    d = 5e-6
    yield 'seam', [circle(r), circle(r, d, r), circle(r, 0, 2*r)]
    yield 'closure', [circle(r), cq.Edge.makeLine((-r, -r+d), (r, -r+d))]
    yield 'bottom_c', [circle(1.0000002), circle(1, 9e-8, -2.95e-7)]
    for h in (5e-7, 2.5e-5, 1e-4):
        yield 'tiny_' + str(h), [circle(50000), circle(50000, -100000, h), circle(50000, 100000, h)]
    yield 'line_seam', [cq.Edge.makeLine((1, 0, 0), (0, 1, 0)),
                        cq.Edge.makeLine((0, -1, 0), (1, math.sin(math.tau), 0))]
    yield 'axial', [circle(10, 0, 0, 0, 180), circle(10, 0, 0.001, 90, 270)]
    yield 'middle', [circle(100), circle(100, -10000, -2e-6), circle(100, 10000, -2e-6)]


def run(m, edges):
    out = {'inputs_ok': all(e.isValid() and e.Length() > hull.EPS for e in edges)}
    step = m.update_hull
    # The next transition depends only on the current entity and angle,
    # the fixed start, and the ordered set of entities still in play.
    seen = {}
    trace = []
    labels = {}

    def label(e):
        return labels.setdefault(id(e), len(labels))

    def checked(current, ix, entities, angles, segments, path):
        state = (label(current), angles[ix], tuple(map(label, entities)), ix)
        trace.append((label(current), label(entities[ix]), angles[ix], len(entities)))
        if state in seen:
            out['repeat'] = [seen[state], len(trace)-1]
            raise RuntimeError('Repeated deterministic transition')
        if len(trace) > 64:
            raise RuntimeError('Step limit')
        seen[state] = len(trace)-1
        return step(current, ix, entities, angles, segments, path)

    m.update_hull = checked
    try:
        w = m.find_hull(edges)
        out.update(closed=w.IsClosed(), valid=w.isValid(), length=w.Length(),
                   sizes=[(s.geomType(), s.Length()) for s in w.Edges()])
        f = cq.Face.makeFromWires(w)
        out.update(face=f.isValid(), area=f.Area())
    except Exception as exc:
        out['error'] = repr(exc)
    finally:
        m.update_hull = step
    out['trace'] = trace
    return out


print('EPS', hull.EPS, 'TOL', hull.TOL)
versions = [('5d71e5f', revision('5d71e5f')), ('bdb3e02', revision('bdb3e02')), ('129d304', hull)]
results = {}
for name, edges in cases():
    results[name] = {}
    for ref, mod in versions:
        rows = []
        for order in itertools.permutations(range(len(edges))):
            row = run(mod, [edges[i] for i in order])
            row['order'] = order
            rows.append(row)
        results[name][ref] = rows
        print(name, ref, 'orders', len(rows), 'valid inputs', sum(r['inputs_ok'] for r in rows),
              'cyclic', sum('repeat' in r for r in rows), 'error', sum('error' in r for r in rows),
              'closed valid', sum(bool(r.get('closed') and r.get('valid') and r.get('face')) for r in rows),
              'first', rows[0])
print('PConfusion', Precision.PConfusion_s())
replay = dict(focused=results, pconfusion=Precision.PConfusion_s(), matrix={})
path = Path('hull_results.json')
for ref, mod in reversed(versions):
    print('Support comparison', ref)
    oracle.find_hull = mod.find_hull
    oracle.main()
    rows = json.loads(path.read_text())
    replay['matrix'][ref] = rows
    path.write_text(json.dumps(replay))
    assert len(rows) == 1734
    assert all(a['input'] == b['input'] for a, b in zip(rows, replay['matrix']['129d304']))
