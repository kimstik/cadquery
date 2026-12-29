"""Probe edge construction at the angular and physical tolerance boundaries."""
from collections import Counter
from pathlib import Path
from math import degrees, pi, tau, ulp, sqrt
import json
from cadquery import Edge, Face, hull
from OCP.Precision import Precision

C,L=Edge.makeCircle,Edge.makeLine
rows=[]

def test(name, value, edges, A=None, length=None, xmin=None):
    for rev in (False, True):
        row=dict(name=name, inputs=value, reverse=rev)
        try:
            w=hull.find_hull(edges[::-1] if rev else edges)
            row.update(closed=w.IsClosed(), valid=w.isValid(), length=w.Length(),n=len(w.Edges()))
            assert row['closed'] and row['valid'], 'wire'
            assert len(list(w))==row['n']==len(w.Vertices()), 'topology'
            for e in w.Edges():
                if e.geomType()=='CIRCLE':
                    lo,hi=e.bounds()
                    assert hi-lo <= tau+1e-14, 'extra-turn'
            if xmin is not None:
                row['xmin']=w.BoundingBox().xmin
                assert row['xmin']>=xmin-1e-6,'xmin'
            if length is not None:
                assert abs(w.Length()-length)<=1e-6,'length'
            f=Face.makeFromWires(w)
            row['area']=f.Area()
            assert f.isValid(),'face'
            if A is not None:assert abs(f.Area()-A)<1e-6,'area'
            row['result']='ok'
        except Exception as exc:
            row['result']=str(exc)[:100] or type(exc).__name__
        rows.append(row)

for h in (9.99999e-6,1e-5,1.0000001e-5,1.0000005e-5,1.001e-5):
    test('turn',h,[C(1000,angle1=0,angle2=90),C(1000,(10000,-h))],xmin=0)
for i in (1,4,5,6,7,8,9,10,12,16,20,22,23,24,30,64,100,1000):
    for a in (0, 1e-9, 1, 37, 90, 112, 135, 180, 270, 325, 359.999999999):
        edges=[C(1),L((0,0),(1+i*ulp(1.),0))]
        test('radial',(i,a),[e.rotate((0,0,0),(0,0,1),a) for e in edges],pi,tau)
for r in (0.001,1,3):
    for n in (.25,.5,.8,1.2,1.6,2):
        test('short-input',(r,n),[C(r,(2,0),angle1=0,angle2=degrees(n*1e-7/r)),L((0,1),(0,-1))],A=2+r)
for i in (1,2,3,4,6,8,16,32,64,128):
    for a in (0,15,30,45,60,90,180,210,270,330):
        # Exactly tangent caps with tiny offsets. The outer half alone has area 2*pi.
        edges=[C(2,angle1=0,angle2=180),C(1,(0,1+i*ulp(1.)))]
        test('internal',(i,a),[e.rotate((0,0,0),(0,0,1),a) for e in edges],2*pi,4+tau)
for i in (.2,.4,.7,.9,1.1,1.25,1.5,1.9,2.1):
    for a in (0,15,30,45,60,90,180,210,270,330):
        # Equal disks at close centers have a known stadium envelope.
        d=i*1.e-7
        edges=[C(1),C(1,(0,d))]
        test('stadium',(i,a),[e.rotate((0,0,0),(0,0,1),a) for e in edges],pi+2*d,tau+2*d)
for a in (0,15,30,45,60,90,180,210,270,330):
    edges=[L((0,0),(-1,1)), L((8e-8,-2e-8),(0,1)), L((1.6e-7,0),(1,1))]
    test('chain',a,[e.rotate((0,0,0),(0,0,1),a) for e in edges],1,2+2*sqrt(2))
Path('boundary.json').write_text(json.dumps(rows))
bad=[r for r in rows if r['result']!='ok']
print('Total',len(rows),'failed',len(bad),Counter((r['name'],r['result']) for r in bad))
for row in bad[:12]:print(row)
assert len(rows)==842 and not bad
