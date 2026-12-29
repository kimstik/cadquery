"""Finite black-box test of find_hull, all input orders included.

Prediction: the hull is invariant under reordering and duplication, including
when a chord endpoint and an arc endpoint share the same supporting line.
The seam of a circle, missing quadrants, and tangencies test ties in support.

Local alphabet per disk: 4 starts x 3 non-full CCW spans in quadrants,
1 full circle and C(4,2) unoriented chords = 19 geometries.
A. Every length 1..3 word on the unit disk. Zero area iff all letters are
   the same chord: three distinct points of a circle are noncollinear.
B. One letter on each of two disks, both orders. Equal unit radii at
   distances 1,2,3 and radii 2,1 at distance 1. Only collinear chord pairs
   are excluded. The horizontal diameters always coincide in line; vertical
   diameters never do. Diagonal lines x +/- y = cx +/- r coincide in 2 more
   pairs at external contact and 2 more at internal contact.
C. At external contact, add either common tangent segment between disk tops
   or between bottoms, all 6 orders. No local chord lies on a tangent line.
The grammar counts labeled inputs, not equivalence modulo rigid motion.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import acos, atan2, cos, dist, hypot, isclose, pi, sin, tau
from pathlib import Path
import signal
from time import monotonic
import warnings

from cadquery import Edge, Face, Wire
from cadquery.hull import find_hull

Q = pi / 2
AXES = [(1, 0), (0, 1), (-1, 0), (0, -1)]
ALPHABET = [f"A{i}{k}" for i in range(4) for k in (1, 2, 3)] + ["O"] + [
    f"L{i}{j}" for i, j in combinations(range(4), 2)
]
DISKS = {"o": (0, 1), "b": (0, 2), "x": (1, 1), "y": (2, 1), "z": (3, 1)}
EXPECTED = {
    "A": sum(19**n - 6 for n in (1, 2, 3)),
    "B-ox": 2 * (19**2 - 1),
    "B-oy": 2 * (19**2 - 3),
    "B-oz": 2 * (19**2 - 1),
    "B-bx": 2 * (19**2 - 3),
    "C": 2 * 6 * 19**2,
}


def endpoints(token):
    if token in ("top", "bottom"):
        h = 1 if token == "top" else -1
        return (0, h), (2, h)
    x, r = DISKS[token[0]]
    i, j = map(int, token[2:])
    if token[1] == "A":
        j = (i + j) % 4
    return tuple((x + r * AXES[k][0], r * AXES[k][1]) for k in (i, j))


def collinear(a, b):
    if a[1] != "L" or b[1] != "L":
        return False
    (x, y), (u, v) = endpoints(a)
    return all((u - x) * (t - y) == (v - y) * (s - x) for s, t in endpoints(b))


def words():
    assert len(set(ALPHABET)) == 19
    for n in (1, 2, 3):
        for w in product(["o" + t for t in ALPHABET], repeat=n):
            if w[0][1] != "L" or len(set(w)) != 1:
                yield "A", w
    for disks in ("ox", "oy", "oz", "bx"):
        for t, u in product(ALPHABET, repeat=2):
            a, b = disks[0] + t, disks[1] + u
            if not collinear(a, b):
                for w in permutations((a, b)):
                    yield "B-" + disks, w
    for t, u, line in product(ALPHABET, ALPHABET, ("top", "bottom")):
        for w in permutations(("o" + t, "y" + u, line)):
            yield "C", w


def edge(token):
    if token in ("top", "bottom") or token[1] == "L":
        p, q = endpoints(token)
        return Edge.makeLine((*p, 0), (*q, 0))
    x, r = DISKS[token[0]]
    if token[1] == "O":
        return Edge.makeCircle(r, (x, 0, 0))
    i, k = map(int, token[2:])
    return Edge.makeCircle(r, (x, 0, 0), (0, 0, 1), i * 90, (i + k) * 90)


def generators(tokens):
    # Each support candidate is (x, y, radius), active on [start, end].
    for t in tokens:
        if t in ("top", "bottom") or t[1] != "O":
            for x, y in endpoints(t):
                yield (x, y, 0), 0, tau
        if t not in ("top", "bottom") and t[1] != "L":
            x, r = DISKS[t[0]]
            i, k = (0, 4) if t[1] == "O" else map(int, t[2:])
            yield (x, 0, r), i * Q, (i + k) * Q


def observed(wire):
    for e in wire.Edges():
        for p in e.startPoint(), e.endPoint():
            assert abs(p.z) < 1e-7
            yield (p.x, p.y, 0), 0, tau
        if e.geomType() == "CIRCLE":
            c, p, r = e.arcCenter(), e.positionAt(0.5), e.radius()
            assert max(abs(c.z), abs(p.z), abs(hypot(p.y - c.y, p.x - c.x) - r)) < 1e-7
            mid = atan2(p.y - c.y, p.x - c.x)
            length = e.Length() / r
            start = (mid - length / 2) % tau
            yield (c.x, c.y, r), start, start + length
        else:
            assert e.geomType() == "LINE", e.geomType()


def value(f, angle):
    x, y, r = f
    return x * cos(angle) + y * sin(angle) + r


def difference(f, g):
    return f[0] - g[0], f[1] - g[1], f[2] - g[2]


def envelope(pieces):
    # The maximum can change only at a domain end or a pairwise equality.
    # Split there, then one interior comparison resolves the entire cell.
    pieces = set(pieces)
    cuts = {0, tau}
    for _, a, b in pieces:
        cuts.update((a % tau, b % tau))
    for (f, _, _), (g, _, _) in combinations(pieces, 2):
        x, y, r = difference(f, g)
        d = hypot(x, y)
        if d and abs(r) <= d:
            p, q = atan2(y, x), acos(-r / d)
            cuts.update(((p - q) % tau, (p + q) % tau))
    cuts = sorted(cuts)
    result = []
    for a, b in zip(cuts, cuts[1:]):
        t = (a + b) / 2
        active = (f for f, lo, hi in pieces if (t - lo) % tau <= hi - lo)
        winner = max(active, key=lambda f: value(f, t))
        if result and result[-1][2] == winner:
            a = result.pop()[0]
        result.append((a, b, winner))
    return result


def primitive(f, t):
    # Antiderivatives of h and (h^2 - h'^2)/2 for convex perimeter and area.
    x, y, r = f
    g = -x * sin(t) + y * cos(t)
    return r * t - g, (r * r * t - g * (value(f, t) + r)) / 2


@lru_cache(None)
def expected(key):
    cells = envelope(generators(key))
    perimeter = area = 0
    for a, b, f in cells:
        p, s = primitive(f, a)
        q, t = primitive(f, b)
        perimeter += q - p
        area += t - s
    assert area > 0
    return cells, perimeter, area


def support_error(ref, out):
    # Extrema of the support difference on each common cell occur at the
    # ends or where (-x sin t + y cos t) vanishes. No direction grid.
    low, high = (0, 0), (0, 0)
    for (a, b, f), (c, d, g) in product(out, ref):
        l, u = max(a, c), min(b, d)
        if l >= u:
            continue
        delta = difference(f, g)
        p = atan2(delta[1], delta[0]) % tau
        for angle in l, u, p, (p + pi) % tau:
            if l <= angle <= u:
                pair = value(delta, angle), angle
                low, high = min(low, pair), max(high, pair)
    return low, high


def check_reference():
    # Independent controls: semicircle, diamond, full disk and stadium.
    for key, perimeter, area in [
        (("oA02",), pi + 2, pi / 2),
        (("oL02", "oL13"), 4 * 2**0.5, 2),
        (("oA02", "oA22"), tau, pi),
        (("oO", "yO"), tau + 4, pi + 4),
    ]:
        _, p, s = expected(key)
        assert isclose(p, perimeter) and isclose(s, area)
    for disk in DISKS:
        for letter in ALPHABET:
            t = disk + letter
            ref = envelope(generators((t,)))
            lo, hi = support_error(ref, envelope(observed(edge(t))))
            assert lo[0] >= -1e-7 and hi[0] <= 1e-7, (t, lo, hi)


def timeout(*args):
    raise TimeoutError("one second per hull")


def check(w):
    ref, p, a = expected(tuple(sorted(set(w))))
    info = {"perimeter": p, "area": a}
    inputs = [edge(t) for t in w]
    try:
        signal.alarm(1)
        h = find_hull(inputs)
    except Exception as e:
        return ("raised:" + type(e).__name__,), dict(info, message=str(e)[:300])
    finally:
        signal.alarm(0)
    if not isinstance(h, Wire):
        return ("not_wire",), dict(info, returned=type(h).__name__)
    flags = []
    if not h.IsClosed():
        flags.append("open")
    if not h.isValid():
        flags.append("invalid_wire")
    if not h.Edges():
        return tuple(flags + ["empty"]), info
    info.update(length=h.Length(), edges=len(h.Edges()))
    if abs(info["length"] - p) > 1e-6:
        flags.append("perimeter")
    low, high = support_error(ref, envelope(observed(h)))
    if low[0] < -1e-6:
        flags.append("under")
        info["under_rad"] = low
    if high[0] > 1e-6:
        flags.append("over")
        info["over_rad"] = high
    if not set(flags).intersection(("open", "invalid_wire")):
        try:
            face = Face.makeFromWires(h)
            if not face.isValid():
                flags.append("invalid_face")
            info["face_area"] = face.Area()
            if abs(info["face_area"] - a) > 1e-6:
                flags.append("area")
        except Exception as e:
            flags.append("face_error")
            info["message"] = str(e)[:300]
    return tuple(flags), info


def main():
    started = monotonic()
    check_reference()
    signal.signal(signal.SIGALRM, timeout)
    counts = Counter()
    tags, patterns = Counter(), Counter()
    outcomes = defaultdict(dict)
    failed, minimal = {}, {}
    seen = set()
    corpus = list(words())
    assert Counter(family for family, _ in corpus) == EXPECTED
    assert len(set(w for _, w in corpus)) == len(corpus)
    print("Expected:", EXPECTED, "total", len(corpus))
    for family, w in corpus:
        with warnings.catch_warnings(record=True) as messages:
            warnings.simplefilter("always")
            flags, data = check(w)
        counts[family] += 1
        seen.add(w)
        key = " ".join(sorted(w))
        label = "+".join(flags) or "pass"
        outcomes[key][" ".join(w)] = label
        patterns[family + ":" + label] += 1
        tags.update(flags)
        if messages:
            tags["warned"] += 1
            data["warnings"] = [str(m.message)[:120] for m in messages[:2]]
        if flags:
            item = dict(family=family, word=w, flags=flags, **data)
            failed[w] = item
            signature = family + ":" + label
            if signature not in minimal:
                minimal[signature] = item
                print("FIRST", json.dumps(item))
        if len(seen) % 1000 == 0:
            print("Progress", len(seen), "failed", len(failed), "seconds", round(monotonic() - started, 2))
        if monotonic() - started > 560:
            break
    disputed = {k: v for k, v in outcomes.items() if len(set(v.values())) > 1}
    mixed = {k: v for k, v in disputed.items() if "pass" in v.values()}
    for item in minimal.values():
        w = item["word"]
        deletions = [s for n in range(1, len(w)) for s in combinations(w, n) if s in seen]
        item["failing_subwords_in_corpus"] = [s for s in deletions if s in failed]
    report = dict(expected=EXPECTED, observed=counts, tested=len(seen), failed=len(failed),
                  tags=tags, patterns=patterns, unordered=len(outcomes),
                  differing_orders=len(disputed), mixed_orders=len(mixed))
    print("RESULTS", json.dumps(report))
    print("Order witnesses", list(mixed.items())[:4])
    report.update(first=minimal, varying=disputed, failures=list(failed.values()))
    Path("hull_results.json").write_text(json.dumps(report, indent=2))
    assert counts == EXPECTED
    assert not failed, f"{len(failed)} anomalous words out of {len(seen)}"


if __name__ == "__main__":
    main()
