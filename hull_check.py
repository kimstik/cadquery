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
