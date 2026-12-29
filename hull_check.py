"""Check the predicted counterexample on production geometry, without editing it."""

from itertools import permutations
import json
from math import atan2, isclose, pi
from pathlib import Path
from subprocess import check_output
from types import ModuleType
from unittest.mock import patch

import cadquery as cq
from cadquery import hull

import hull_proof


def load(rev):
    source = check_output(["git", "show", f"{rev}:cadquery/hull.py"])
    if rev == "129d304":
        assert Path(hull.__file__).read_bytes() == source
        return hull
    module = ModuleType("cadquery.hull_" + rev)
    module.__package__ = "cadquery"
    exec(compile(source, rev + "/hull.py", "exec"), vars(module))
    return module


def measure(m, order, r, d, h):
    circles = {"A": (0, r, r), "B": (d, r, r), "C": (d, r + h, r + h)}
    edges = [cq.Edge.makeCircle(rad, (x, y, 0)) for x, y, rad in map(circles.get, order)]
    path = []
    original = m.update_hull

    def label(a):
        return next(key for key, value in circles.items() if value == (a.c.x, a.c.y, a.r))

    def trace(current, *args):
        if len(path) > 12:
            raise RuntimeError("march step bound exceeded")
        if not path:
            path.append(label(current))
        next_entity, angle = original(current, *args)
        path.append(label(next_entity))
        return next_entity, angle

    with patch.object(m, "update_hull", trace):
        wire = m.find_hull(edges)
    face = cq.Face.makeFromWires(wire)
    area = face.Area()
    top = cq.Vertex.makeVertex(d, 2 * (r + h), 0)
    return dict(path="".join(path), closed=wire.IsClosed(), valid=face.isValid(), area=area,
                ymax=face.BoundingBox().ymax, outside=face.distance(top))


def run():
    failures = []
    for rev in ("129d304", "bdb3e02", "5d71e5f"):
        m = load(rev)
        for r, d, h in [(1, 4, 1), (3, 8, 2)]:
            # Two trapezoids of height d plus sectors with angles pi +/- 2 atan(h/d).
            R = r + h
            expected = (r + R) * d + pi * (r*r + R*R) / 2 + (R*R - r*r) * atan2(h, d)
            smaller = 2 * r * d + pi * r*r
            for order in ["AC", "AB"] + ["".join(p) for p in permutations("ABC")]:
                row = dict(rev=rev, order=order, r=r, d=d, h=h, expected=expected if "C" in order else smaller)
                try:
                    row.update(measure(m, order, r, d, h))
                    row["correct"] = row["valid"] and row["closed"] and isclose(row["area"], row["expected"])
                    if rev == "129d304":
                        lost = "B" in order and ("C" not in order or order.index("B") < order.index("C"))
                        assert row["path"] == ("ABA" if lost else "ACA")
                        assert row["closed"] and row["valid"]
                        assert isclose(row["area"], smaller if lost else expected)
                        assert isclose(row["outside"], 2*h if lost else 0, abs_tol=1e-7)
                except Exception as e:
                    row["error"] = repr(e)
                    if rev == "129d304":
                        failures.append(row)
                print(json.dumps(row))
                report["data"].append(row)
    assert not failures, failures


report = dict(data=[])
try:
    run()
finally:
    try:
        report["proved"] = hull_proof.verify()
    finally:
        Path("hull_results.json").write_text(json.dumps(report, indent=2))
