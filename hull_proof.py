"""Exact real obligations for directed tangents and the support envelope.

Prediction: A=(0,r;r), B=(d,r;r), C=(d,r+h;r+h) with B before C
in the entity list yields A->B->A, not A->C->A. B is contained in C.
Snapping uses exact reals with stated analytic hypotheses, not floating point.
"""

from z3 import And, If, Ints, Not, Or, Reals, SolverFor, is_true, sat, simplify, unsat


results = []


def check(name, assumptions, claim, logic="QF_NRA"):
    s = SolverFor(logic)
    s.set(timeout=20000)
    s.add(*assumptions)
    assert s.check() == sat, (name, "empty or unresolved assumptions", s.reason_unknown())
    s.reset()
    s.set(timeout=20000)
    s.add(simplify(And(*assumptions, Not(claim)), som=True))
    status = s.check()
    print(name, status, flush=True)
    assert status == unsat, (name, s.model() if status == sat else s.reason_unknown())
    results.append(name)


def identity(name, *equations):
    # Expand differences to polynomial normal form instead of searching for roots.
    for lhs, rhs in equations:
        remainder = simplify(lhs - rhs, som=True)
        assert is_true(simplify(remainder == 0)), (name, remainder)
    print(name, "identical", flush=True)
    results.append(name)


def oriented_tangent():
    # For any unit outward normal N=(u,v), the displacement of contacts is
    # t*(-v,u), t >= 0. Add k*N (k = r1-r2) to recover center displacement.
    k, t, u, v = Reals("k t u v")
    x, y = k*u - t*v, k*v + t*u
    norm = k*k + t*t
    identity("every directed support satisfies arc_arc numerators and length",
             (x*x+y*y, norm*(u*u+v*v)), (k*x+t*y, norm*u), (k*y-t*x, norm*v))
    # Thus q = k^2 + t^2 for unit N.
    q, x, y = Reals("q x y")
    check("nested or internally tangent circles have no positive bridge",
          [q == norm, q <= k*k], And(q == k*k, t == 0))
    # Conversely, clear the positive denominator q; t=sqrt(q-k^2) makes
    # q-norm zero, so both components agree and (nx,ny)/q is unit length.
    q = x*x + y*y
    nx, ny = k*x + t*y, k*y - t*x
    identity("arc_arc yields a unit outward normal and a forward bridge",
             (nx*nx+ny*ny, q*norm), (q*x-k*nx+t*ny, x*(q-norm)), (q*y-k*ny-t*nx, y*(q-norm)))


def support_order():
    # Rotate coordinates so the common outward support normal is (0,-1).
    # For circles with contacts (s1,0), (s2,0), let d=s2-s1, e=r2-r1.
    # Turn the normal CCW through 2*atan(t), multiplying supports by 1+t^2.
    d, e, t = Reals("advance radius_diff half_angle_tangent")
    den = 1+t*t
    nx, ny = 2*t, t*t-1
    gain = d*nx + e*ny + e*den
    identity("exact right support difference at a tie", (nx*nx+ny*ny, den*den), (gain, 2*t*(d+e*t)))
    check("larger radius wins every positive turn at equal contacts",
          [d == 0, e > 0, t > 0], gain > 0)
    check("farther contact wins a sufficiently small positive turn",
          [d > 0, t > 0, Or(e >= 0, t*(-e) < d)], gain > 0)


def contact_tie():
    r, d, h, eps = Reals("radius distance excess eps")
    domain = [eps >= 0, r > eps, h > eps, d > h + eps]
    # A=(0,r;r), B=(d,r;r), C=(d,r+h;r+h). All bottoms have y=0.
    circles = [(0, r, r), (d, r, r), (d, r + h, r + h)]

    def forward(i, j):
        x0, y0, r0 = circles[i]
        x1, y1, r1 = circles[j]
        x, y, k = x1 - x0, y1 - y0, r0 - r1
        q = x * x + y * y
        # For these pairs the positive bridge length is exactly d.
        nx, ny = k * x + d * y, k * y - d * x
        bridge = And(q > (k + eps) ** 2, q > (k - eps) ** 2, d * d == q - k * k)
        return bridge, q * x - k * nx, q * y - k * ny

    ab, ac, ba, ca = (forward(i, j) for i, j in [(0, 1), (0, 2), (1, 0), (2, 0)])
    check("AB and AC both exist and point exactly east", domain,
          And(ab[0], ac[0], ab[1] > 0, ac[1] > 0, ab[2] == 0, ac[2] == 0))
    check("BA points west, CA southwest", domain,
          And(ba[0], ca[0], ba[1] < 0, ba[2] == 0, ca[1] < 0, ca[2] < 0))
    x, y = Reals("relative_x py")
    check("B is contained in C, with a unique common point", domain + [x*x + (y-r)**2 <= r*r],
          Or(x*x + (y-r-h)**2 < (r+h)**2, And(x == 0, y == 0)))
    check("BC rejected, but C protrudes beyond both AB supports", domain,
          And(h*h <= (h+eps)**2, 2*(r+h) > 2*r + eps))


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def diff(a, b):
    return a[0]-b[0], a[1]-b[1]


def side(a, b, n):
    return cross(diff(b, a), diff(n, a))


def unit(v):
    return dot(v, v) == 1


def chord_interval():
    # Work in a's frame. Its positive x axis is the cut of the CCW order.
    a, b, n = Reals('ax ay'), Reals('bx by'), Reals('nx ny')
    frame = lambda w: (dot(a, w), cross(a, w))
    identity('unit rotation preserves length and chord sign',
             (dot(frame(n), frame(n)), dot(a, a)*dot(n, n)),
             (side(frame(a), frame(b), frame(n)), dot(a, a)*side(a, b, n)))
    a = (1, 0)
    domain = [unit(b), unit(n), b[0] != 1]
    # Both b and n are after the cut, except for n = a. Within either
    # half-turn (0,pi] or (pi,2*pi) a positive cross product means earlier.
    upper_b, upper_n = b[1] >= 0, n[1] >= 0
    before = Or(And(upper_n, Not(upper_b)), And(upper_n == upper_b, cross(n, b) > 0))
    check('open CCW interval iff right of chord (minor, semicircle or major)', domain,
          (side(a, b, n) < 0) == And(n[0] != 1, before))
    check('the only unit directions on the chord are its endpoints', domain,
          (side(a, b, n) == 0) == Or(n[0] == 1, And(n[0] == b[0], n[1] == b[1])))


def support_roots():
    # d = center_B - center_A, k = r_A - r_B. At unit n the advantage
    # of B is E-k, and Y is the tangential advance from contact A to B.
    x, y, k, s, u, v = Reals('dx dy k s u v')
    d, n = (x, y), (u, v)
    q, E, Y = dot(d, d), dot(d, n), cross(n, d)
    identity('normal and tangent components reconstruct every direction',
             (E*E + Y*Y, q*dot(n, n)), (q*u, E*x + Y*y), (q*v, E*y - Y*x),
             (x*dot(n, n), E*u - Y*v), (y*dot(n, n), E*v + Y*u))
    # Multiply roots and test direction by q to keep all identities polynomial.
    cw = k*x + s*y, k*y - s*x
    ccw = k*x - s*y, k*y + s*x
    for name, root, t in [('CW', cw, s), ('CCW', ccw, -s)]:
        identity(name + ' root length, support and signed contact advance',
                 (dot(root, root), q*(k*k+s*s)), (dot(root, d), q*k), (cross(root, d), q*t))
    identity('directed root chord measures negative support difference',
             (side(cw, ccw, (q*u, q*v)), -2*s*q*(E-k)))
    q, E, Y = Reals('q E Y')
    domain = [q == E*E + Y*Y]
    crossing = domain + [q > k*k, s > 0, s*s == q-k*k]
    check('all ties reconstruct one of the two distinct roots', crossing,
          And(q > 0, (E == k) == Or(And(E == k, Y == s), And(E == k, Y == -s))))
    chord = -2*s*q*(E-k)
    check('B wins exactly on open CW to CCW, A on the complement except ties', crossing,
          And((E > k) == (chord < 0), (E < k) == (chord > 0), (E == k) == (chord == 0)))
    check('strict containment: larger radius wins on the entire common domain', domain + [q < k*k],
          And((E > k) == (k < 0), (E < k) == (k > 0)))
    check('internal contact: larger radius wins except at the common contact', domain + [q == k*k, k != 0],
          And((E-k)*k <= 0, (E == k) == And(Y == 0, E*k > 0)))
    check('identical disks: all contacts and supports coincide', domain + [q == 0, k == 0],
          And(E == k, Y == 0))


def arc_frame():
    # For proper arc S->E, rotate axes to (right normal to E-S, E-S)/length.
    start, end, p = Reals('sx sy'), Reals('ex ey'), Reals('px py')
    chord = diff(end, start)
    frame = lambda w: (cross(w, chord), dot(w, chord))
    S, E, P = map(frame, [start, end, p])
    identity('right-handed chord frame before division by length',
             (dot(P, P), dot(chord, chord)*dot(p, p)),
             (dot(S, P), dot(chord, chord)*dot(start, p)),
             (S[0], E[0]), (E[1] - S[1], dot(chord, chord)),
             (E[1] + S[1], dot(end, end)-dot(start, start)),
             (S[0]-P[0], side(start, end, p)))
    l, b, c = Reals('length b c')
    check('unit endpoints become (a,-b), (a,b) with b strictly positive',
          [l > 0, (b-c)*l == l*l, (b+c)*l == 0], And(2*b == l, b == -c, b > 0))


def arc_support():
    a, b, u, v, x, y = Reals('a b u v x y')
    S, E, M = (a, -b), (a, b), (-1, 0)
    n, p = (u, v), (x, y)
    proper = [unit(E), b > 0]
    domain = proper + [unit(n)]
    identity('arc is exactly x >= a in this frame', (side(S, E, p), 2*b*(a-x)))
    check('a feasible radial contact uniquely maximizes support on the unit circle',
          [unit(n), unit(p)], And(dot(n, p) <= 1, (dot(n, p) == 1) == And(u == x, v == y)))
    # Outside the arc the larger endpoint projection is a*u + b*abs(v).
    # Mirror y and v if v<0. Then v>=0 and the preferred endpoint is E.
    check('endpoint support difference and tie', domain,
          And((dot(n, E) > dot(n, S)) == (v > 0), (dot(n, E) == dot(n, S)) == (v == 0)))
    check('exterior normal lies between endpoint normal and outward chord normal',
          domain + [u < a, v >= 0], b*u - a*v < 0)
    identity('exterior support gap decomposes into radial and chord terms',
             (b*dot(n, diff(p, E)), v*dot(E, diff(p, E)) + (b*u - a*v)*(x-a)))
    radial, coef = Reals('radial coef')
    check('no interior point ties either winning endpoint outside the arc',
          [radial <= 0, coef < 0, v >= 0, x > a], v*radial + coef*(x-a) < 0)
    check('complement splits exactly at M, right normal to the closing chord E->S', domain,
          And((side(E, M, n) < 0) == And(u < a, v > 0),
              (side(M, S, n) < 0) == And(u < a, v < 0),
              And(u < a, v == 0) == And(u == -1, v == 0)))
    check('M equals the negative normalized endpoint sum only on a minor arc', proper,
          And((2*a < 0) == (cross(S, E) < 0), (2*a == 0) == (cross(S, E) == 0)))


def tie_order():
    # Advance along T=(-ny,nx), then radius, orders ties on the next open cell.
    # t = tan(turn/2) can have either sign. Only compare candidates still active.
    d, e, t = Reals('advance radius_excess t')
    gain = 2*t*(d + e*t)
    small = [t != 0, Or(d == 0, t*t*e*e < d*d)]
    check('both one-sided winners: signed advance first, then larger radius', small,
          And((gain > 0) == Or(d*t > 0, And(d == 0, e > 0)),
              (gain == 0) == And(d == 0, e == 0)))
    L, k = Reals('L k')
    # For d!=0, n=+/-d/L gives E=+/-L. For d=0 every E=0.
    check('extremal directions witness necessity of containment', [L >= 0],
          And((L-k <= 0) == And(k >= 0, L*L <= k*k),
              (-L-k >= 0) == And(k <= 0, L*L <= k*k),
              And(L-k > 0, -L-k < 0) == (L*L > k*k)))


def counterexamples():
    # A=((0,0),27), B=((24,10),2). Normals from east to north.
    s, m, w = Reals('root midpoint_component one_thirteenth')
    domain = [s > 0, s*s == 51, m > 0, 2*m*m == 1, 13*w == 1]
    advantage = lambda x, y: 24*x + 10*y - 25
    check('counterexample: ends AND midpoint miss two switches on a quarter turn', domain,
          And(advantage(1, 0) < 0, advantage(m, m) < 0, advantage(0, 1) < 0,
              unit((12*w, 5*w)), advantage(12*w, 5*w) > 0,
              600+10*s > 0, 250-24*s > 0, 600-10*s > 0, 250+24*s > 0))
    # Outer arc center 0 radius 2, south->east. Inner circle center (1,0)
    # radius 1. Same contact (2,0) at east. The outer arc ends right there.
    u, v = Reals('u v')
    check('counterexample: nested disk wins as soon as outer arc expires',
          [unit((u, v)), u > 0, v > 0], And(2 > 1+u, 1+u > 2*u, 1+u > -2*v))
    check('counterexample: equal ends do not distinguish a point from a full turn',
          [unit((u, v)), u != 1], And(side((1, 0), (1, 0), (u, v)) == 0, u < 1))


def interval_maximum():
    # On a closed proper overlap, set n=d/|d|. The same arc-support lemma
    # now maximizes d.p-k over directions p, rather than over input points.
    a, b, u, v, x, y = Reals('a b u v x y')
    n, p = (u, v), (x, y)
    direction = [unit((a, b)), b > 0, unit(n)]
    witness = If(u >= a, u, a), If(u >= a, v, If(v >= 0, b, -b))
    peak = dot(n, witness)
    check('closed overlap maximum is attained at the proposed direction', direction,
          And(unit(witness), witness[0] >= a, peak == If(u >= a, 1, a*u+b*If(v >= 0, v, -v))))
    check('no feasible direction exceeds that maximum', direction + [unit(p), x >= a],
          dot(n, p) <= peak)
    L, k, lo, hi, sample = Reals('L k lo hi sample')
    # The bound above is sharp. For d=0 take L=0 and any unit n.
    large = If(u >= a, 1, If(lo > hi, lo, hi))
    check('A dominates iff both ends and any feasible d/length pass the comparison',
          [L >= 0, lo <= 1, hi <= 1, sample <= large],
          And((L*large <= k) == And(L*lo <= k, L*hi <= k, Or(u < a, L <= k)),
              Or(L*large > k, L*sample <= k)))


def clip_events():
    # Use any order coordinate on [0,4) after the seam, with 4 = 0. Roots
    # are canonical; a cell from the list merge may end at 4. Never assume
    # that a subinterval shorter than half a turn contains at most one root.
    U, V, L, R, x = Reals('cw ccw lo hi x')
    common = [U >= 0, U < 4, V >= 0, V < 4, U != V, L >= 0, L < R, R <= 4]

    def inside(y):
        p = If(y == 4, 0, y)
        return If(U < V, And(U < p, p < V), Or(U < p, p < V))

    def right(y):
        return Or(y == U, inside(y))

    def event(y):
        return And(L < y, y < R)

    cut = Or(event(U), event(V))
    check('without a strict interior root, the right owner at L wins throughout (L,R)',
          common + [Not(cut), x > L, x < R], And(inside(x) == right(L), x != U, x != V))
    check('without a strict interior root, both closed ends agree or tie',
          common + [Not(cut)], And(Or(L == U, L == V, inside(L) == right(L)),
                                   Or(If(R == 4, 0, R) == U, If(R == 4, 0, R) == V,
                                      inside(R) == right(L))))
    for root, other, after in [(U, V, True), (V, U, False)]:
        a, b = If(And(other < root, other > L), other, L), If(And(other > root, other < R), other, R)
        before_x, after_x = (a+root)/2, (root+b)/2
        check('an interior ' + str(root) + ' forces both strict winners', common + [event(root)],
              And(L < before_x, before_x < root, root < after_x, after_x < R,
                  before_x != other, after_x != other, inside(before_x) != after, inside(after_x) == after))
    reached_u, reached_v = And(L < U, U <= x), And(L < V, V <= x)
    owner = If(reached_u, Or(Not(reached_v), U > V), And(Not(reached_v), right(L)))
    check('last event through x gives its right owner even on a clipped wrap or exact tie',
          common + [L <= x, x < R], owner == right(x))


def support_face():
    # Take either incident open cell and put its limiting contact at the origin.
    # A fixed input point remains feasible even if its source arc has expired.
    # Its offset along N is h and along the signed turn direction is d.
    h, d, z, r = Reals('height advance positive_turn radius')
    # N=(0,-1), T=(1,0), coordinates reflected in x on the left-hand cell.
    normal = (2*z, z*z-1)
    gain = dot(normal, (d, -h)) - dot(normal, (0, r)) - r*(1+z*z)
    identity('fixed point versus incident owner on either side of an event',
             (gain, h + 2*d*z - (h+2*r)*z*z))
    # Given any open cell of width w in the half-angle coordinate, construct
    # a strict interior z with B*z < A to witness either contradiction below.
    w, A, B = Reals('width A B')
    check('witness turn fits every positive cell width',
          [w > 0, A > 0, B >= 0, z*(1+w)*(A+B) == w*A],
          And(z > 0, z < w, z < 1, B*z < A))
    small = [z > 0, z < 1, r >= 0]
    check('a point beyond the limiting support would beat the incident owner',
          small + [h > 0, z*(h+2*r+2*If(d >= 0, d, -d)) < h], gain > 0)
    check('a tied point past the limiting contact would beat the incident owner',
          small + [h == 0, d > 0, z*r < d], gain > 0)
    # Apply these two contradictions on each side, including to the opposite
    # limiting contact. They have equal height and bracket every tied point.
    left, right, p = Reals('left right p')
    check('only the limiting contacts are needed for a forward supporting bridge',
          [left-p <= 0, p-right <= 0],
          And(left <= right, Or(left < right, And(left == p, p == right)),
              (right-p)*left + (p-left)*right == (right-left)*p))


def near_contact():
    # A=((0,0),2), B=((1+delta,0),1); every nonzero delta exposes a cap.
    eps, delta = Reals('eps delta')
    D = 1+delta
    check('counterexample: any additive containment tolerance can erase a true cap',
          [eps > 0, delta > 0, delta < eps], And(D*D <= (1+eps)**2, D*D > 1, D+1 > 2))


def snap_radius():
    # Before snapping, d is center distance, k=abs(dr), L is the bridge
    # length, and t is the absolute angular displacement from an exact root.
    d, k, L, e, t = Reals('distance abs_dr length error displacement')
    crossing = [e >= 0, k >= 0, d-k > e, L > 0, L*L == (d-k)*(d+k)]
    P, D = Reals('projection signed_dr')
    check('containment shortcut loses at most e on its common domain',
          [e >= 0, k >= 0, -d <= P, P <= d, d-k <= e, Or(D == k, D == -k)],
          If(D >= 0, P-D, D-P) <= e)
    check('angular tolerance is smaller than half the shorter separation', crossing,
          And(d > 0, e*d < L*L, 2*k*e < L*L))
    # The short separation is 2*alpha, sin(alpha)=L/d <= alpha. This
    # analytic inequality is a hypothesis, not a transcendental Z3 claim.
    alpha, tol, gap, s, u = Reals('alpha tol gap first second')
    check('neither cyclic root gap can collapse by shifting both crossings',
          [L > 0, d > 0, e >= 0, e*d < L*L, L*tol == e, d*alpha >= L,
           gap >= 2*alpha, u-s == gap, s >= 0], s+tol < u-tol)
    S, U, w = Reals('snapped_start snapped_stop angle')
    changed = And(s < w, w < u) != And(S < w, w < U)
    check('a changed owner lies within tolerance of an exact root',
          [tol >= 0, s+tol < u-tol, s-tol <= S, S <= s+tol, u-tol <= U, U <= u+tol, changed],
          Or(And(s-tol <= w, w <= s+tol), And(u-tol <= w, w <= u+tol)))
    # Rotation by signed t changes support at a root by
    # dr*(cos(t)-1) +/- L*sin(t). Use |sin(t)|<=|t| and 1-cos(t)<=t^2/2.
    c, sn, a, b = Reals('cosine sine signed_dr signed_length')
    check('analytic bounds imply a two-sided support error bound',
          [t >= 0, -t <= sn, sn <= t, c <= 1, 2*(1-c) <= t*t,
           -k <= a, a <= k, -L <= b, b <= L],
          And(2*(a*(c-1)+b*sn) <= 2*L*t + k*t*t, -2*(a*(c-1)+b*sn) <= 2*L*t + k*t*t))
    budget = [e >= 0, k >= 0, L > 0, 2*k*e < L*L, t >= 0]
    check('e/length yields strict loss below 5e/4 for e positive', budget + [L*t <= e],
          If(e == 0, t == 0, 4*L*t+2*k*t*t < 5*e))
    check('four fifths of the tolerance limits support loss to 0.96e', budget + [5*L*t <= 4*e],
          50*L*t+25*k*t*t <= 48*e)
    # Alternatively, the displacement chord is at most |t|, so loss <= d*|t|.
    check('e/d is sufficient using the unit chord bound',
          [e >= 0, d > 0, d*t <= e, s >= 0, s <= t], d*s <= e)


def sharpness():
    # For any 0<e<=1 use d=5, dr=3, L=4. Place the start root at
    # 2*atan(e/8) < e/4 after lo=0, using atan(z)<z for positive z.
    # Tangent half-angle identities give cos=(64-e^2)/D, sin=16*e/D.
    e, h = Reals('error h')
    D, c, s = 64+e*e, 64-e*e, 16*e
    x, y = 3*c-4*s, 3*s+4*c
    identity('scaled input reconstructs the proposed start root and distance',
             (x*x+y*y, 25*D*D), (3*x+4*y, 25*c), (3*y-4*x, 25*s))
    check('counterexample: shifting start to zero can cost strictly more than e',
          [e > 0, e <= 1], And(5-3 > e, 3*D-x > e*D))
    # Normalize e to 1 and take k=1/h, d=k+1+h. Let N=h*L^2. A shift
    # of 2*atan(1/(2L)) < 1/L loses (4L^2+2k)/(4L^2+1).
    N = (1+h)*(2+h+h*h)
    loss, den = 4*N+2, 4*N+h
    check('5/4 is approached arbitrarily closely by valid shifts', [h > 0, h <= 1],
          And(den > 0, (5-4*h)*den < 4*loss, 4*loss < 5*den))


def merge_budget():
    # Pointwise inductive step at a fixed normal. Every returned contact
    # belongs to one of the pieces on the same overlap. Leaves are exact.
    A, B, p, q, z = Reals('true_A true_B piece_A piece_B returned')
    E, F, delta = Reals('left_error right_error merge_loss')
    best = If(p >= q, p, q)
    check('merge adds one local loss to the larger child bound',
          [A-p >= 0, A-p <= E, B-q >= 0, B-q <= F, Or(z == p, z == q), best-z <= delta],
          And(If(A >= B, A, B) >= z, If(A >= B, A, B)-z <= If(E >= F, E, F)+delta))
    # Pairwise reduction plus one possible unpaired carry: if the size fits
    # 2*M inputs this round, the next size fits M (M an integer power of 2).
    size, count, M = Ints('size next_size M')
    check('balanced round halves a power-of-two size bound, including odd carry',
          [size > 1, size <= 2*M, Or(size == 2*count, size+1 == 2*count)], count <= M, "QF_LIA")


def face_normal():
    # A line has sweep zero. A tangent at fraction f of a CCW arc has
    # direction (f-1/2)*sweep relative to its directed chord.
    a, b, g, p, f = Reals('sweep1 sweep2 corner pi sample')
    chords = g+(a+b)/2
    turn = g+(1-f)*a+f*b
    convex = [a >= 0, b >= 0, g >= 0, p > 0, chords > 0, chords <= p, f > 0, 2*f < 1]
    identity('tangent vs chord turn', (2*(chords-turn),(1-2*f)*(b-a)))
    check('minimum sweep first: positive turn up to the chord turn', convex+[a <= b],
          And(turn > 0, turn <= chords, (turn == p) == And(chords == p, a == b)))
    check('lens with shorter sweep first: positive normal', convex+[chords == p, a < b],
          And(turn > 0, turn < p))
    check('lens with longer sweep first: negative normal', convex+[chords == p, b < a],
          And(turn > p, turn < 2*p))
    check('equal sweep lens: parallel tangents for every sample', convex+[chords == p, a == b],
          turn == p)
    # Deliberate gaps break the exact chord assumption. The direct cross test
    # needs neither the gap size nor the sweeps. No normalization error modeled.
    x,y,u,v,eps = Reals('ax ay bx by angular')
    ab, ba = x*v-y*u, u*y-v*x
    chosen = If(ab > eps, ab, If(ba > eps, ba, ab))
    check('two edges: either the selected turn is positive or both are parallel within tolerance',
          [eps >= 0], Or(chosen > eps, And(ab >= -eps, ab <= eps, ba >= -eps, ba <= eps)))
    # Compare the actual lookups with uncertain cross errors bounded by h.
    err1, err2, h = Reals('err1 err2 h')
    check('two directions: robust positive order outside the angular band',
          [eps >= 0,h >= 0,h <= eps, -h <= err1,err1 <= h, -h <= err2,err2 <= h,
           Or(ab > eps+h,ab < -eps-h)],
          If(ab+err1 > eps, ab > 0, And(ba+err2 > eps,ba > 0)))


def verify():
    face_normal()
    oriented_tangent()
    support_order()
    contact_tie()
    chord_interval()
    support_roots()
    arc_frame()
    arc_support()
    tie_order()
    counterexamples()
    interval_maximum()
    clip_events()
    support_face()
    near_contact()
    snap_radius()
    sharpness()
    merge_budget()
    return results


if __name__ == '__main__':
    print(len(verify()), 'exact obligations passed')
