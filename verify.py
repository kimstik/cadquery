import sys, math, itertools, json, time, statistics
from pathlib import Path
from collections import Counter
import signal
import coverage

case = sys.argv[1]
if case in ('unit','probe'):
    cov = coverage.Coverage(branch=True,include=['cadquery/hull.py'],config_file=False,data_file=None)
    cov.set_option('report:exclude_lines',[])
    cov.start()
    import pytest
    rc=pytest.main(['-q','--tb=short','tests/test_hull.py','tests/test_sketch.py'])
    if case=='probe':
        from cadquery import hull, Edge
        try:
            with pytest.raises(ValueError):hull.find_hull([Edge.makeLine((0,0,0),(0,0,1))])
            import boundary_check
        finally:
            cov.stop()
            cov.report(show_missing=True)
            cov.json_report(outfile='probe_coverage.json')
    else:
        cov.stop()
        cov.report(show_missing=True)
        cov.json_report(outfile='hull_coverage.json')
    sys.exit(rc)

import cadquery as cq
from cadquery import hull
import hull_check as fixtures
import support_check as oracle

if case=='support':
    oracle.main()
    rows=json.loads(Path('hull_results.json').read_text())
    assert len(rows)==1734 and all(row['result']=='ok' for row in rows)
elif case=='focused':
    signal.signal(signal.SIGALRM, oracle.interrupt)
    rows=[]
    for name, edges in fixtures.cases():
        for seq in itertools.permutations(edges):
            specs = [oracle.measure(e) for e in seq]
            ref = oracle.partition(specs)
            length, area = oracle.integrals(ref)
            # Use original edges, not the roundtrip of almost-closed inputs.
            build = oracle.build
            iterator = iter(seq)
            oracle.build = lambda _: next(iterator)
            try:
                out=oracle.inspect(specs,ref,length,area)
            except Exception as exc:
                out={'result':'exception','error':repr(exc)}
            finally:
                oracle.build = build
            rows.append(dict(out,case=name,specs=specs,area=area,length=length))
    Path('hull_results.json').write_text(json.dumps(rows))
    print(Counter((x['case'],x['result']) for x in rows))
    for x in rows:
        if x['result']!='ok':print(x['case'],x['result'],x.get('error'),x.get('found_A'),x.get('area'),x.get('found_L'),x.get('length'))
    assert len(rows)==62 and all(r['result']=='ok' for r in rows)
elif case=='speed':
    prev=fixtures.revision('bdb3e02')
    for n in (8, 100, 400):
        for what in ('lines','concentric','disks','mixed'):
            edges=[]
            for i in range(n):
                a=math.tau*i/n
                x,y=n*math.cos(a),n*math.sin(a)
                if what=='lines':e=cq.Edge.makeLine((x,y),(0,0))
                elif what=='concentric':e=fixtures.circle(i+1)
                elif what=='disks':e=fixtures.circle(1,x,y)
                else:e=fixtures.circle(1,x,y,0,180) if i%2 else cq.Edge.makeLine((x,y),(0,0))
                edges.append(e)
            times=[]
            for m in (prev,hull):
                t=[]
                for _ in range(3):
                    start=time.perf_counter()
                    try:
                        signal.alarm(4)
                        w=m.find_hull(edges)
                        assert w.IsClosed()
                    except Exception as exc:
                        print(what,n,m.__name__,str(exc)[:120]);t=[];break
                    finally:signal.alarm(0)
                    t.append((time.perf_counter()-start)*1000)
                times.append(round(statistics.median(t),3) if t else None)
            print(what,n,times)
