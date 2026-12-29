"""Independent closed form targets, diverse contacts across the polar seam."""
from transform_check import models, alter, compare, describe, hull, cq, pi, tau, line, arc
from collections import Counter
from pathlib import Path
from math import atan, sqrt
import json


def extra():
    yield 'internal_decimal', lambda: [arc(6.1), arc(1.2, (4.9, 0))], 37.21*pi, 6.1*tau
    yield 'internal_binary', lambda: [arc(6), arc(1, (5.000000000000001, 0))], 36*pi, 6*tau
    yield 'internal_match', lambda: [arc(1, (0,1)),arc(1, (4,1)),arc(2, (4,2))], 2.5*pi+3*(4+atan(.25)), 8+3*pi+2*atan(.25)
    yield 'rotated_halves', lambda: [arc(2, angle1=a, angle2=a+180) for a in (90,270)], 4*pi, 4*pi
    yield 'triangle_chain', lambda: [line((-1, s), p) for s in (-1,1) for p in [(1,s*1.2e-7), (1+2e-8,s*4e-8)]], 2, 2+2*sqrt(5)


def test(name, edges, ref_a, ref_l, key, scale):
    for rev in (False, True):
        es=edges[::-1] if rev else edges
        result=compare(hull,es,scale,ref_a,ref_l)
        status=result.pop('status')
        row=dict(name=name, variant=key, reverse=rev, result=status)
        if status!='ok':
            row.update(result_details=result, A=ref_a,L=ref_l, geometry=[describe(e) for e in es])
        rows.append(row)


rows=[]
for name,build,area,length in [*models(),*extra()]:
    obj=build()
    edges=obj._faces.Edges() if isinstance(obj,cq.Sketch) else obj
    for angle in (0, 1e-9, 1, 17, 30, 37, 45, 67.5, 89.999999999, 90, 105, 135, 179.999999999, 180, 270, 359.999999999):
        for scale,offset in [(1,0),(1,1e6),(.01,10000),(100,12345)]:
            if name=='triangle_chain' and scale!=1:
                continue
            variant=(angle,scale,offset,angle in (1,17,90,105))
            es=alter(edges,*variant)
            assert es and all(e.isValid() for e in es)
            test(name,es,area,length,variant,scale)
    Path('stress.json').write_text(json.dumps(rows))

bad=[r for r in rows if r['result']!='ok']
print('Cases',len(rows),'failures',len(bad),Counter((r['name'],r['result']) for r in bad))
for r in bad[:8]:print(str(r)[:420])
assert len(rows)==4416 and not bad
