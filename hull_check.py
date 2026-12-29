"""Compare original hull coverage with targeted geometry probes, then stop tracing."""

import json
from itertools import permutations
from math import hypot, pi
from pathlib import Path

import coverage
import pytest


source = 'cadquery/hull.py'
results = {}


def report(cov, name):
    path = Path('hull_' + name + '.json')
    cov.json_report(outfile=str(path))
    data = json.loads(path.read_text())
    assert list(data['files']) == [source]
    item = data['files'][source]
    assert not item['excluded_lines']
    results[name] = {key: item[key] for key in ('summary', 'missing_lines', 'missing_branches')}
    print(name, results[name])


def probe(name, edges, expected):
    from cadquery import hull, Face

    rows = []
    for order in permutations(range(len(edges))):
        seq = [edges[i] for i in order]
        arcs, points = hull.convert_and_validate(seq)
        start = hull.select_lowest(arcs, points)
        row = dict(order=order, expected=expected, start_radius=getattr(start, 'r', None))
        try:
            w = hull.find_hull(seq)
            row.update(closed=w.IsClosed(), wire_valid=w.isValid(), length=w.Length())
            f = Face.makeFromWires(w)
            row.update(valid=f.isValid(), area=f.Area())
            row['ok'] = row['closed'] and row['wire_valid'] and row['valid'] and abs(row['area'] - expected) < 1e-5
        except Exception as exc:
            row.update(error=repr(exc), ok=False)
        rows.append(row)
    print(name, len(rows), 'failures:', sum(not r['ok'] for r in rows), rows[0])
    results[name] = rows


def probes():
    from cadquery import Edge, hull

    # atan2(-0.0, -0.0) would return -pi instead of the zero-contact sentinel.
    p, q = hull.Point(0.0, 0.0), hull.Point(-0.0, -0.0)
    angle, segment = hull.pt_pt(p, q)
    assert segment.a is p and segment.b is q and angle == 0
    assert repr(p) != repr(q) and p == q
    results['signed_zero'] = [repr(p), repr(q), angle]

    # Two annular supports on opposite sides of x=0 share a cell neighbour.
    # The first separation is within EPS, the second is not.
    circle = Edge.makeCircle
    for offset, count in ((0.25 * hull.EPS, 1), (0.75 * hull.EPS, 2)):
        pair = [circle(2, (x, 0, 0)) for x in (-offset, offset)]
        for seq in permutations(pair):
            arcs, points = hull.convert_and_validate(seq)
            assert len(arcs) == count and not points
        results['circles across zero ' + str(offset)] = count

    outer, right = circle(2), circle(2, (5, 0, 0))
    for dx in (0, 0.0001, 0.001):
        inner = circle(1, (-dx, -1, 0))
        # The inner disc protrudes by at most hypot(1, dx) - 1. The two
        # original hulls are lower bounds, within 1e-5 for these offsets.
        print('left offset', dx, 'radial excess', hypot(1, dx) - 1, 'EPS', hull.EPS)
        probe('pair ' + str(dx), [outer, inner], 4 * pi)
        probe('capsule ' + str(dx), [outer, inner, right], 20 + 4 * pi)

    # No y tie required: the smaller circle can start strictly lower and to the right.
    child = circle(1, (0.0001, -1.00000002, 0))
    probe('lower child', [outer, child], 4 * pi)

    # The same near contact, now strictly contained with positive clearance.
    child = circle(1, (-0.0001, -0.99999998, 0))
    assert hypot(0.0001, 0.99999998) < 1
    probe('strict interior', [outer, child], 4 * pi)

    # A line normal to XY leaves just one projected vertex, not a closed wire.
    with pytest.raises(ValueError, match='Hull could not be closed'):
        hull.find_hull([Edge.makeLine((2, 3, 0), (2, 3, 4))])


def sensitivity():
    from cadquery import Edge, hull

    # Test whether rejecting genuine external tangents accounts for both failures.
    # Recompile only arc_arc in memory, after both coverage snapshots are frozen.
    text = Path(source).read_text()
    fragment = text[text.index('def arc_arc('):text.index('NO_TANGENT =')]
    rule = 'd2 <= (abs(dr) + EPS) ** 2'
    assert fragment.count(rule) == 1
    scope = vars(hull).copy()
    exec(fragment.replace(rule, 'd2 <= dr ** 2'), scope)
    original = hull.arc_arc
    try:
        hull.arc_arc = scope['arc_arc']
        pair = [Edge.makeCircle(2), Edge.makeCircle(1, (-0.0001, -1, 0))]
        probe('strict rule pair', pair, 4 * pi)
        probe('strict rule capsule', pair + [Edge.makeCircle(2, (5, 0, 0))], 20 + 4 * pi)
    finally:
        hull.arc_arc = original


def main():
    # The repository's stub pattern excludes match because of Tuple[float, ...].
    cov = coverage.Coverage(branch=True, include=[source], data_file=None, config_file=False)
    cov.set_option('report:exclude_lines', [])
    cov.start()
    status = pytest.main(['-q', 'tests/test_hull.py', 'tests/test_sketch.py'])
    cov.stop()
    results['pytest'] = int(status)
    report(cov, 'baseline')
    cov.start()
    try:
        probes()
    finally:
        cov.stop()
        report(cov, 'coverage')
        Path('hull_results.json').write_text(json.dumps(results, indent=2))
    sensitivity()
    Path('hull_results.json').write_text(json.dumps(results, indent=2))
    return status


if __name__ == '__main__':
    raise SystemExit(main())
