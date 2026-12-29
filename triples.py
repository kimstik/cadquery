"""Check near-degenerate homothetic families and large regular offsets."""
from collections import Counter
from itertools import permutations
from math import acos, cos, hypot, pi, sin, sqrt, tau
from pathlib import Path
import json
from cadquery import Edge, Face, Location, hull
from cadquery.func import circle, face, rect


def metrics(edges, area, length, n=None):
    w = hull.find_hull(edges)
    assert w.IsClosed() and w.isValid(), 'wire'
    assert len(w.Edges()) == len(set(w.Vertices())) == len(list(w)), 'topology'
    if n is not None:
        assert len(w.Edges()) == n, ('size', len(w.Edges()), n)
    assert abs(w.Length() - length) < max(1e-6, length*1e-10), ('length', w.Length(), length)
    f = Face.makeFromWires(w)
    assert f.isValid(), 'face'
    assert abs(f.Area() - area) < max(1e-6, area*1e-10), ('area', f.Area(), area)
    return w


def sizes():
    for n in (8, 100, 400):
        points = [(n*cos(tau*i/n), n*sin(tau*i/n)) for i in range(n)]
        p = 2*n*n*sin(pi/n)
        a = n*n*n*sin(tau/n)/2
        # The hull of equal disks is the offset of the polygon of centers.
        metrics([Edge.makeCircle(1, pt) for pt in points], a + p + pi, p + tau, 2*n)
        metrics([Edge.makeLine(pt, (0, 0)) for pt in points], a, p, n)
        metrics([Edge.makeCircle(i+1) for i in range(n)], pi*n*n, tau*n, 1)
    print('Regular polygon and offset checks passed at 8, 100 and 400')


def fusion():
    base = face(rect(w=64, h=75))
    hull_edges = (rect(40, 40).moved(Location(44,0,0)) + circle(20).moved(Location(82,0,0))).Edges()
    for a in (0, 17, 45, 89.9, 90, 120, 150, 180, 210, 270, 300, 330):
        args = (0,0,0), (0,0,1), a
        w = hull.find_hull([e.rotate(*args) for e in hull_edges])
        f = face(w)
        assert f.normalAt().z > 0, a
        clean = base.rotate(*args).fuse(f).clean()
        assert clean.isValid() and len(clean.Faces()) == 1, a
        assert abs(clean.Area()-(6800+200*pi))<1e-6, a
    print('12 fuse cases passed')


def triples():
    for shift in (0, 1e4, 1e6):
        for angle in (0, 13, 37, 90, 180, 270, 337):
            for mid in (1.0001, 1.25, 1.9, 2.999):
                for delta in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10):
                    # The segment joining centers has length 2*(1+delta).
                    # A middle disk is the corresponding blend of the other two.
                    d = 2*(1+delta)
                    z = sqrt((d-2)*(d+2)) + 2*(pi/2-acos(2/d))
                    length, area = 4*pi+2*z, 5*pi+4*z
                    edges = [Edge.makeCircle(r, (.3+(3-r)*(1+delta),0)).rotate((0,0,0),(0,0,1),angle).translate((shift,-shift,0)) for r in (3,mid,1)]
                    for i,es in enumerate(permutations(edges)):
                        yield (shift, angle, mid, delta, i), es, area, length


rows = []
for case, es, expected_area, expected_length in triples():
    try:
        w = metrics(es, expected_area, expected_length)
        # The CCW support contact never jumps in the reverse direction.
        parts = [hull.arc_envelope(a) for a in hull.convert_and_validate(es)[0]]
        env = hull.merge(hull.merge(*parts[:2]),parts[2])
        for k, (end, (p, r)) in enumerate(env):
            q, s = env[(k+1)%len(env)][1]
            assert (q.y-p.y)*cos(end)-(q.x-p.x)*sin(end) >= -1e-7, 'backtrack'
        result = 'ok'
    except Exception as e:
        result = type(e).__name__ + ': ' + str(e)[:120]
    rows.append(dict(inputs=case, result=result))
Path('triples.json').write_text(json.dumps(rows))
bad=[x for x in rows if x['result']!='ok']
print('Triples',len(rows),'failures',len(bad),Counter(x['result'].split('(')[0] for x in bad))
for row in bad[:10]: print(row)
sizes()
fusion()
assert len(rows)==2520 and not bad
