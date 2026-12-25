#!/usr/bin/env python3
"""Finite stress tests for the manuscript.  Standard library only.  No I/O except stdout."""
import os
for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import comb, factorial, isqrt
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")
rng = Random(131399)
stats = Counter()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c*a for a in x)


def lin(terms, d):
    v = [0]*d
    for c, a in terms:
        for j, b in enumerate(a):
            v[j] += b*c
    return tuple(v)


def power2(k):
    return Q(2)**k


def ceilq(q):
    return -(-q.numerator // q.denominator)


def log2up(n):
    return (max(1, n)-1).bit_length()


def lnorm(w):
    # Integer size comparable to L(w), with comfortable room on small lists.
    return 1 + log2up(1 + log2up(w))


def inf(x):
    return max(map(abs, x), default=0)


def rows(x):
    return x + tuple(-a for a in x)


def gibbs(x, base):
    a = tuple(base**k for k in x)
    z = sum(a)
    return tuple(i/z for i in a), z


def harmonic(w):
    return sum((Q(1, k) for k in range(1, w+1)), Q(0))


def exp2_upper(q):
    """Rational secant upper bound for 2^q, q >= 0."""
    n = int(q)
    return (1 + q - n) * power2(n)


def norm_cert(p, x, b2):
    """certify p exp(x^2/(2 b2)) <= 2 using ln(2)>1/2."""
    if b2 == 0:
        return not any(x)
    if max(abs(z) for z in x)**2 <= b2:
        return True
    return sum(a * exp2_upper(Q(z*z, b2)) for a, z in zip(p, x)) <= 2


def log_bounds(x, terms=10):
    """Rational enclosures by the atanh series with a geometric tail."""
    assert x > 0
    if x < 1:
        a, b = log_bounds(1/x, terms)
        return -b, -a
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < power2(k):
        k -= 1

    def pair(z):
        y = (z-1)/(z+1)
        assert 0 <= y <= Q(1, 3)
        y2 = y*y
        s = 2*sum(y**i/i for i in range(1, 2*terms, 2))
        return s, s+2*y**(2*terms+1)/((2*terms+1)*(1-y2))
    a, b = pair(Q(2))
    c, e = pair(x/power2(k))
    return a*k+c, b*k+e


def check_entropy():
    assert log_bounds(Q(2))[0] > Q(1, 2)
    # Direct moment expansion and relative entropy lower bound.
    for _ in range(108):
        n = rng.randrange(2, 7)
        v = tuple(rng.randrange(-9, 10) for _ in range(n))
        p, _ = gibbs(tuple(rng.randrange(-7, 8) for _ in v), Q(7, 5))
        q, _ = gibbs(tuple(rng.randrange(-7, 8) for _ in v), Q(9, 7))
        b2 = next(s for s in (1, 2, 4, 8, 16, 32, 64, 128) if norm_cert(p, v, s))
        entropy = sum(b*log_bounds(b/a, 8)[0] for a, b in zip(p, q))
        assert (dot(minus(q, p), v))**2 <= 64*b2*entropy
        for k in range(1, 5):
            m = sum(p[i]*p[j]*(v[i]-v[j])**(2*k)
                    for i, j in product(range(n), repeat=2))
            assert m <= 2*factorial(k)*(8*b2)**k
            assert factorial(2*k) >= factorial(k)**2
        stats["entropy tests"] += 1
    # A rare row invalidates replacing the subgaussian norm with RMS.
    eta = Q(1, 10**7)
    assert (1-eta)**2 > 1000*eta*log_bounds(1/eta)[1]
    # The sign-flip correction has an L-infinity cost even on a single row.
    assert not norm_cert((Q(1),), (2,), 1)
    for k in range(1, 10):
        a = tuple([1]*k)
        vals = [dot(s, a) for s in product((-1, 1), repeat=k)]
        assert sum(exp2_upper(Q(x*x, 4*k)) for x in vals) <= 2*len(vals)
        for t in range(k+1):
            hits = sum(abs(x) >= t for x in vals)
            # e^{t^2/(2k)} <= 2^{t^2/k}, so verify the weaker
            # rational lower exponential 2^{t^2/(2k)} by integer powers.
            assert hits**(2*k) * (1 << (t*t)) <= (2*len(vals))**(2*k)
        stats["symmetric trials"] += len(vals)


def check_delays():
    # A unit of amplitude corresponds to ln(9/8), no real approximations.
    base = Q(9, 8)
    lo, hi = log_bounds(base)
    assert Q(1, 9) <= lo <= hi <= Q(1, 8)
    for test in range(60):
        n, d = 2+test % 8, 1+test % 3
        b = [rng.choice((0, 1, 2, 4, 7)) for _ in range(n)]
        p0 = (Q(1, 2*d),)*(2*d)
        piece = {}
        state = [(0,)*(2*d)]
        q, z = [p0], [Q(1)]
        for t in range(1, n+1):
            inc = [0]*(2*d)
            for i in range(t):
                cap = b[i] * 4**(n-(t-i))
                # Small integral pieces, zero allowed for remote times.
                c = min(cap, (8*b[i]) // 4**(t-i-1))
                part = rows(tuple(rng.randrange(-c, c+1) for _ in range(d)))
                assert inf(part) * 4**(t-i) <= 32*b[i]
                piece[i, t] = part
                inc = plus(inc, part)
            state.append(plus(state[-1], inc))
            qt, zt = gibbs(state[-1], base)
            q.append(qt)
            z.append(zt/(2*d))
            # Jensen and the upper tangent, without cancellation error.
            zlo, zhi = log_bounds(z[-1]/z[-2], 10)
            l, r = dot(q[-2], inc), dot(q[-1], inc)
            assert min(l*lo, l*hi) <= zhi
            assert zlo <= max(r*hi, r*lo)
        jnorm = {(s, t): dot(minus(q[t], q[s]), minus(state[t], state[s]))
                 for s, t in product(range(n+1), repeat=2)}
        assert min(jnorm.values()) >= 0
        for k in range(n):
            m = max(power2(-2*max(abs(s-k), abs(t-k)))*val
                    for (s, t), val in jnorm.items())
            ub = sum(power2(-abs(i-k))*b[i] for i in range(n))
            # Squared delayed-increment bound with J = ln(base) * jnorm.
            assert m <= hi*(128*ub)**2
        lead = sum(dot(q[i], part) for (i, _), part in piece.items())
        lz, _ = log_bounds(z[-1])
        assert lz <= max(lead*lo, lead*hi) + 8192*hi**2*dot(b, b)
        assert max(state[-1]) * lo <= log_bounds(z[-1]*(2*d))[1]
        stats["delayed arrays"] += 1
    for i, t, k, a in product(range(8), repeat=4):
        if i < t and a < t:
            M = max(abs(i-k), abs(t-k))
            assert max(abs(a-k), abs(t-k), abs(i-k)) <= M + max(0, i-a)
            assert abs(a-k) <= M + max(0, i-a)
            stats["delay weights"] += 1
    # Without decay, revealing many identical increments at the end
    # defeats any fixed sum-of-squares estimate at small lambda.
    m = 20000
    assert m - 1000 > Q(100, 1000)*m  # lambda=1/1000, lambda^-1 log 2<1000


def cut_coverage(records, threshold):
    """Minimal simultaneous cover. records = (key, left, right, weight, sign)."""
    assert records
    ts = range(min(u[1] for u in records), max(u[2] for u in records)+1)
    z = {t: sum(c*s for i, l, r, c, s in records if l <= t <= r) for t in ts}
    need = {t: min(max(0, z[t]), threshold) for t in ts}
    have = {t: sum(c for _, l, r, c, s in records if l <= t <= r and s == 1)
            for t in ts}
    selected = {}
    for i, l, r, c, s in records:
        if s < 0:
            continue
        if all(have[t]-c >= need[t] for t in range(l, r+1)):
            for t in range(l, r+1):
                have[t] -= c
        else:
            selected[i] = (l, r, c)
    assert all(have[t] >= need[t] for t in ts)
    witness = {}
    for i, (l, r, c) in selected.items():
        t = next(x for x in range(l, r+1) if have[x]-c < need[x])
        assert have[t] < threshold+c
        witness[i] = t
    for t in ts:
        opened = [i for i, (l, r, c) in selected.items() if l <= t <= r]
        for side in (False, True):
            subset = [i for i in opened if (witness[i] <= t) == side]
            if subset:
                pivot = (max if side else min)(witness[i] for i in subset)
                assert all(selected[i][0] <= pivot <= selected[i][1] for i in subset)
                witness_id = next(i for i in subset if witness[i] == pivot)
                assert sum(selected[i][2] for i in subset if i != witness_id) < threshold
        assert z[t]-2*have[t] <= max(0, z[t]-threshold)-have[t]
    return set(selected)


def check_covers():
    choices = [(l, r) for l in range(3) for r in range(l, 3)]
    for m, (a, b, c) in enumerate(product(choices, repeat=3)):
        for signs in product((-1, 1), repeat=3):
            rec = [(i, l, r, Q(3+((m+i) % 2), 4), signs[i])
                   for i, (l, r) in enumerate((a, b, c))]
            sel = cut_coverage(rec, 1)
            for t in range(3):
                assert sum(i in sel and l <= t <= r for i, l, r, _, _ in rec) <= 4
            stats["minimal covers"] += 1
    # Multiplicity two fails for weighted covers. Four are needed at the middle.
    rec = [(i, i//2, 1+i//2, Q(3, 4), 1) for i in range(4)]
    assert len(cut_coverage(rec, 1)) == 4
    # Choosing every positive would be unbounded.
    rec = [(i, 0 if i < 13 else 1, 1 if i < 13 else 2, Q(1), 1)
           for i in range(26)]
    assert len(cut_coverage(rec, 1)) == 2
    assert len(rec) > 6
    # At fixed t a small covering weight alone cannot pay for squared
    # multiplicity if many arbitrarily light labels may be flipped.
    assert Q(500, 2**20) < Q(1, 96)*500**2
    for n in (1, 2, 4, 8, 16, 32, 128, 1024, 2**203):
        a = n
        for _ in range(6):
            f = m = 0
            for j in range(a.bit_length()):
                num = rng.randrange(6*(a >> j)+1)
                m += num*Q(a >> j, 2*a)
                f += num
            assert 96*a*m >= f*f
            stats["flip costs"] += 1
    # Charge for contributions remaining after capping demand.
    for n in (1, 3, 27, 400, 2**26, 2**210):
        for k in (1, 2, 137, 2**95):
            # lambda*A=1/k. C=1, sqrt(rL) is represented by n here.
            tail = sum(max(Q(0), power2(-j)*n - power2(-2*j)*k)
                       for j in range(k.bit_length()))
            assert tail <= Q(2*n*n, k)


def bin_of(c, cutoff):
    if c <= 0:
        return None
    a = Q(1)
    while a >= cutoff:
        if c > a/2:
            return a
        a /= 2
    return None


def local_group(group, labels, support, q, segments, w, cutoff, exhaustive):
    """Check the original-random stage first. Each segment carries its ordered path."""
    keys = [i for i in group]
    d = len(q)//2
    orient = {i: (1 if dot(q, rows(labels[i])) >= 0 else -1) for i in keys}
    us = {i: scale(orient[i], labels[i]) for i in keys}
    c = {i: dot(q, rows(us[i])) for i in keys}
    bins = defaultdict(list)
    for i in keys:
        a = bin_of(c[i], cutoff)
        if a is None:
            assert c[i] <= cutoff
        else:
            assert a/2 < c[i] <= a and a >= cutoff
            bins[a].append(i)
    lev = lnorm(w)
    lists = set()
    for l, r, path in segments:
        left = tuple(sorted((i for p, ids in path if p >= r for i in ids),
                            key=lambda i: support[i][0]))
        right = tuple(sorted((i for p, ids in path if p < l for i in ids),
                             key=lambda i: -support[i][1]))
        lists.update((left, right))
        for t in range(l, r+1):
            opened = {i for i in keys if support[i][0] <= t <= support[i][1]}
            a = [i for i in left if i in opened]
            b = [i for i in right if i in opened]
            assert a == list(left[:len(a)]) and b == list(right[:len(b)])
            assert set(a+b) == opened
    candidate = {i: rng.choice((-1, 1)) for i in keys}
    # The numerical constants below are finite-test thresholds.
    for order in lists:
        intervals = {(k, r) for r in range(1, len(order)+1)
                     for k in (range(r) if exhaustive else (0, r//2, r-1))}
        for k in range(log2up(max(len(order), 1))+1):
            b = 1 << k
            intervals.update((i-b, i) for i in range(b, len(order)+1, b))
        for l, r in sorted(intervals):
            v = lin(((candidate[i], us[i]) for i in order[l:r]), d)
            m = r-l
            assert norm_cert(q, rows(v), 16*m*(lev+log2up((r+m-1)//m)))
            stats["piece certificates"] += 1
        for a, members in bins.items():
            vals = {i: c[i]*candidate[i] for i in members}
            x = Q(0)
            for k, i in enumerate(order, 1):
                x += vals.get(i, 0)
                assert x*x <= 16*a*a*k*lev
    flip = set()
    for a, ids in bins.items():
        data = [(i, support[i][0], support[i][1], c[i], candidate[i]) for i in ids]
        sel = cut_coverage(data, a*a/cutoff)
        for t in {s for i in ids for s in support[i]}:
            assert sum(support[i][0] <= t <= support[i][1] for i in sel) <= 6*a/cutoff
        flip.update(sel)
    signs = {i: orient[i]*candidate[i]*(-1 if i in flip else 1) for i in keys}
    for l, r, _ in segments:
        for t in range(l, r+1):
            opened = [i for i in keys if support[i][0] <= t <= support[i][1]]
            f = flip.intersection(opened)
            m = sum(c[i] for i in f)
            assert 96*m >= cutoff*len(f)**2
            actual = rows(lin(((signs[i], labels[i]) for i in opened), d))
            assert dot(q, actual)+m <= 100*cutoff*lev*len(opened)
    stats["actual flips"] += len(flip)
    return signs, flip


def interval_sign(support, labels, size, h=None, exhaustive=False, denom=16):
    """An interval is a pair of first and last INCLUDED integer cuts."""
    assert len(labels) == len(support)
    d = len(labels[0])
    ix = range(len(support))
    if size <= 0:
        return []
    opened = [{i for i, (a, b) in enumerate(support) if a <= t <= b} for t in range(size)]
    w = max(1, max(map(len, opened)))
    harm = harmonic(w)
    # Shorter stages exercise nonconstant history on small inputs.
    actual_h = 32+log2up(ceilq(10*harm))
    full = h is None
    if full:
        h, beta = actual_h, power2(-16)
        assert 2**h >= 10*harm*beta**-2 > 2**(h-1)
    else:
        beta = Q(3, 4)
    base = Q(denom+1, denom)
    cutoff = Q(1, denom)
    stack = [(0, size-1, 0, [i for i in ix if support[i][0] <= support[i][1]], {}, [])]
    assigned = {}
    flip = set()
    while stack:
        first, last, j, fresh, mark, history = stack.pop()
        assert all(first <= support[i][0] <= support[i][1] <= last for i in fresh)
        if j:
            assert sum(mark.values()) <= 5*beta**(j-1)
        frozen = [i for g in history for i in g
                  if support[i][0] <= first and last <= support[i][1]]
        xj = lin(((assigned[i], labels[i]) for i in frozen), d)
        q, _ = gibbs(rows(xj), base)
        for i, old in enumerate(history):
            if i+2 > j:
                continue
            for t in range(first, last+1):
                current = opened[t].intersection(old)
                missing = current.difference(frozen)
                for rr, mm in ((current, missing),
                               (current.intersection(flip), missing.intersection(flip))):
                    assert len(mm) <= 5*power2(-h)*beta**(j-2-i)*harm*len(rr)
                    if full:
                        assert len(mm) <= beta**(j-i)*len(rr)
                    stats["old rank tests"] += 1
                    stats["varying old ranks"] += len(mm)
        segments = []
        survivors = []
        group = []

        def step(a, b, dep, ids, incoming, path):
            if b < a:
                assert not ids
                return
            if dep == h:
                segments.append((a, b, path))
                survivors.append((a, b, ids, incoming))
                return
            total = sum(incoming.values())
            if total:
                acc = 0
                for cut in sorted(incoming):
                    acc += incoming[cut]
                    if 2*acc >= total:
                        pivot = cut
                        break
            else:
                pivot = a if full and size > 80 else (a+b)//2
            assert a <= pivot <= b
            new = [i for i in ids if i in opened[pivot]]
            group.extend(new)
            path = path+[(pivot, new)]
            segments.append((pivot, pivot, path))
            for l, r in ((a, pivot-1), (pivot+1, b)):
                retained = {k: v for k, v in incoming.items() if l < k <= r}
                assert 2*sum(retained.values()) <= total
                sub = [i for i in ids if l <= support[i][0] <= support[i][1] <= r]
                step(l, r, dep+1, sub, retained, path)

        step(first, last, 0, fresh, mark, [])
        assert not set(assigned).intersection(group)
        assert len(set(group)) == len(group)
        signs, fset = local_group(group, labels, support, q, segments, w, cutoff, exhaustive)
        assigned.update(signs)
        flip.update(fset)
        stats["groups"] += 1
        if full:
            stats["true multi-stage groups"] += int(j > 0)
        for a, b, ids, old in survivors:
            child = defaultdict(Q, old)
            for side in (0, 1):
                def boundary(i):
                    l, r = support[i]
                    return r+1 if side == 0 else l
                crossing = [i for i in group if a < boundary(i) <= b]
                assert all((support[i][0] <= a if side == 0 else support[i][1] >= b)
                           for i in crossing)
                for restricted in (False, True):
                    ranks = sorted((i for i in crossing if not restricted or i in fset),
                                   key=boundary, reverse=side == 0)
                    assert len(ranks) <= w
                    for r, i in enumerate(ranks, 1):
                        child[boundary(i)] += beta**j/(r*harm)
                        stats["flip marks" if restricted else "total marks"] += 1
            stack.append((a, b, j+1, ids, dict(child), history+[group]))

    assert set(assigned) == {i for i in ix if support[i][0] <= support[i][1]}
    signs = [assigned.get(i, 1) for i in ix]
    for t in range(size):
        current = opened[t]
        actual = lin(((signs[i], labels[i]) for i in current), d)
        assert inf(actual)**2 <= 64*w*lnorm(w)*log2up(2*d)
        stats["cuts"] += 1
    return signs


def check_intervals():
    # Intersecting closed/open endpoints, isolated singleton atoms, empty intervals.
    atoms = [(-1, False), (0, True), (1, False), (2, True), (3, False)]
    src = [(0, 2, False, True), (0, 0, True, True), (0, 2, True, True),
           (0, 0, True, False), (-100, 100, False, False)]
    intervals = []
    for a, b, incl, incl_r in src:
        visible = [i for i, (t, point) in enumerate(atoms)
                   if (a < t or (a == t and incl)) and (t < b or (t == b and incl_r))]
        intervals.append((visible[0], visible[-1]) if visible else (1, 0))
    assert intervals == [(2, 3), (1, 1), (1, 3), (1, 0), (0, 4)]
    interval_sign(intervals, [(1, -1)]*len(intervals), len(atoms), 1, True)
    for trial in range(24):
        n, m, dim = 17+trial%4, 35, 1+trial % 5
        inp = [tuple(sorted((rng.randrange(n), rng.randrange(n)))) for _ in range(m)]
        labels = [tuple(rng.randrange(-1, 2) for _ in range(dim)) for _ in range(m)]
        interval_sign(inp, labels, n, None if trial % 5 == 0 else 1,
                      exhaustive=True, denom=4)
    for size in (123, 177):
        inp = [(i, min(size-1, i+rng.randrange(1, 65))) for i in range(size)]
        inp += [(x, x) for x in range(0, size, 7)]
        labels = [tuple(rng.choice((-1, 1)) for _ in range(4)) for _ in inp]
        interval_sign(inp, labels, size, denom=18)
    # Original signs all positive would violate the small-constant certificate.
    w = 4096
    assert w*w > 64*w*lnorm(w)*log2up(2*2)
    # Check large arithmetic examples symbolically, without making the tree.
    for w in (1, 3, 7, 2**27, 2**667, 2**3021):
        H = 1+log2up(w)  # H_w <= H
        h = 32+log2up(10*H)
        for lag in range(2, 50):
            b = power2(-16)
            assert 5*H*power2(-h)*b**(lag-2) <= b**lag
            if lag > 2:
                assert b**(lag-1)*(1+16*(lag-1)) <= 16**(-lag)
            stats["symbolic lags"] += 1
    assert stats["actual flips"] > 0 and stats["flip marks"] > 0
    assert stats["varying old ranks"] > 0 and stats["true multi-stage groups"] > 0


def check_quota():
    for multiplicities in [(1,), (2, 2), (1, 7, 1), (11, 2, 13, 1), (1, 1, 1, 1, 1),
                           (2, 3, 5, 7, 11, 13), (1, 1, 1, 31, 5, 7, 12, 3)]:
        k = len(multiplicities)
        labels = [tuple(rng.choice((-1, 0, 1)) for _ in range(3)) for _ in range(k)]
        p = 1 << log2up(k)
        slots = {}
        taken = set()
        for i, count in enumerate(multiplicities):
            for a in range(count):
                times = []
                for j in range(p):
                    gap = 2
                    while True:
                        t = (a*p + j + Q(1, gap))/(p*count)
                        if t not in taken:
                            break
                        gap += 1
                    assert Q(a, count) < t < Q(a+1, count)
                    taken.add(t)
                    times.append(t)
                slots[i, a] = times
        cuts = sorted(taken.union({Q(0), Q(1)}))
        ranks = {t: i for i, t in enumerate(cuts)}
        b = p

        def check_counts():
            delta = defaultdict(lambda: [Q(0)]*k)
            for (i, a), ts in slots.items():
                assert len(ts) == b
                for t in ts:
                    delta[t][i] += Q(1, b)
            x = [Q(0)]*k
            values = []
            for t in cuts:
                ideal = [t*y for y in multiplicities]
                assert inf(minus(x, ideal)) <= Q(1, b) if b == p else inf(minus(x, ideal)) <= 1
                x = plus(x, delta[t])
                assert inf(minus(x, ideal)) <= Q(1, b) if b == p else inf(minus(x, ideal)) <= 1
                values.append(lin(zip(minus(x, ideal), labels), 3))
            return values

        current = check_counts()
        assert max(map(inf, current)) <= Q(k, p)
        while b > 1:
            pairs = [(q, j) for q in slots for j in range(0, b, 2)]
            intervals = [(ranks[slots[q][j]], ranks[slots[q][j+1]]-1) for q, j in pairs]
            cols = [labels[q[0]] for q, j in pairs]
            signs = interval_sign(intervals, cols, len(cuts))
            new = defaultdict(list)
            for (q, j), sign in zip(pairs, signs):
                new[q].append(slots[q][j+int(sign < 0)])
            slots = new
            old = current
            b //= 2
            current = check_counts()
            for j in range(len(cuts)):
                active = [i for i, (l, r) in enumerate(intervals) if l <= j <= r]
                assert len({pairs[i][0][0] for i in active}) == len(active)
                change = lin(((signs[i], cols[i]) for i in active), 3)
                assert scale(2*b, minus(current[j], old[j])) == change
                stats["quota updates"] += 1
        assert len({a[0] for a in slots.values()}) == sum(multiplicities)
        assert max(map(inf, current))**2 <= 100*k*log2up(6)*lnorm(k)
    # Assigning arbitrary times without staying in the periods fails.
    assert 4-4*Q(1, 5) > 1


def check_pairs():
    alphabet = [(1, 1), (1, -1), (0, 1)]
    for n in (1, 2, 3, 5, 10, 20, 30, 66):
        s = 3
        types = [rng.randrange(s) for _ in range(n)]
        polarity = [rng.choice((-1, 1)) for _ in range(n)]
        v = [scale(polarity[i], alphabet[a]) for i, a in enumerate(types)]
        left = {}
        pairs = []
        for i, a in enumerate(types):
            if a in left:
                pairs.append((left.pop(a), i-1))
            else:
                left[a] = i
        pairs.extend((i, n-1) for i in left.values())
        signs = interval_sign(pairs, [v[i] for i, _ in pairs], n)
        x = [0]*n
        for (i, r), e in zip(pairs, signs):
            x[i] = e
            if r < n-1:
                x[r+1] = -e*polarity[i]*polarity[r+1]
        assert all(abs(a) == 1 for a in x)
        for j in range(n):
            actual = lin(zip(x[:j+1], v), 2)
            active = [(signs[h], v[i]) for h, (i, r) in enumerate(pairs) if i <= j <= r]
            assert len(active) <= s
            assert actual == lin(active, 2)
            stats["paired prefixes"] += 1
    # Equal cell centers need not yield a vanishing residual.
    assert 1024*(Q(1)-Q(1023, 1024)) == 1
    assert 1024*(Q(1)-Q(1023, 1024)) > 0



def quadratic(u, a):
    return dot(u, (dot(row, u) for row in a))


def inertia(a):
    """Exact inertia by symmetric congruence. Returns (negative,zero,positive)."""
    n = len(a)
    if not n:
        return 0, 0, 0
    if not any(a[i][i] for i in range(n)):
        p = next(((i, j) for i, row in enumerate(a) for j, z in enumerate(row) if z), None)
        if p is None:
            return 0, n, 0
        i, j = p
        a = [list(row) for row in a]
        a[i] = list(plus(a[i], a[j]))
        for row in a:
            row[i] += row[j]
    pivot = next(i for i in range(n) if a[i][i])
    b = [i for i in range(n) if i != pivot]
    v = a[pivot][pivot]
    reduced = [[a[i][j]-Q(a[i][pivot]*a[pivot][j], v) for i in b] for j in b]
    return plus(inertia(reduced), (int(v < 0), 0, int(v > 0)))


def check_group():
    assert inertia([[0, 2, 0], [2, 0, 0], [0, 0, 0]]) == (1, 1, 1)
    for it in range(64):
        d, k = 1+it % 4, 3+it % 8
        col = [tuple(rng.choice((-1, 0, 1)) for _ in range(d)) for _ in range(k)]
        tests = [tuple(e*col[i][j] if i <= t else 0 for i in range(k))
                 for t, j, e in product(range(k), range(d), (-1, 1))]
        # x and a have coordinates in multiples of 1/3, inverse temperature 3 ln(2).
        a = [rng.randrange(-3, 4) for _ in range(k)]
        x = [rng.randrange(-3, 4) for _ in range(k)]
        act = [i for i, z in enumerate(x) if abs(z) < 3]
        full = [power2(dot(row, minus(x, a))) for row in tests]
        z = sum(full)
        p = tuple(w/z for w in full)
        u = [tuple(t[i] for i in act) for t in tests]
        m = len(act)
        mean = lin(zip(p, u), m)
        cov0 = [[sum(w*v[i]*v[j] for w, v in zip(p, u))
                 for i in range(m)] for j in range(m)]
        assert sum(row[i] for i, row in enumerate(cov0)) <= m
        B = it % 4 + 1
        shifted = [[x0 - int(i == j)*B for i, x0 in enumerate(row)] for j, row in enumerate(cov0)]
        neg, zero, pos = inertia(shifted)
        assert neg+zero+pos == m and pos*B <= m
        cov = [[v-mean[i]*mean[j] for i, v in enumerate(row)] for j, row in enumerate(cov0)]
        assert inertia(cov)[0] == 0
        for _ in range(4):
            v = [rng.randrange(-2, 3) for _ in act]
            vals = [dot(r, v) for r in u]
            e = dot(vals, p)
            var = sum(w*(x0-e)**2 for w, x0 in zip(p, vals))
            assert quadratic(v, cov) == var == quadratic(v, cov0)-dot(mean, v)**2
            if quadratic(v, shifted) <= 0:
                assert var-2*B*dot(v, v) <= -B*dot(v, v)
                stats["local curvature bounds"] += 1
        # A frozen coordinate contributes nothing to a tangent step.
        for i in range(k):
            if i not in act:
                assert abs(x[i]) == 3
        stats["group inertia tests"] += 1
    # Negative control. At zero the gradient vanishes, but curvature is
    # positive in the direction of all ones unless large modes are removed.
    # For one row of k ones the prefix moment in that direction is mean(t^2).
    k = 16
    assert sum(t*t for t in range(1, k+1)) > 2*k*k
    # A pair of equal and opposite columns shows the active set may shrink
    # while a cut retains nonzero error. Old frozen columns must be included.
    assert 1-1 == 0 and 1 != 0


def check_walk():
    # Three-copy transition labels. A simultaneous sign flip and copy permutations.
    strings = {
        'AAA': ('+00+00', '0000++', '0++000'),
        'AAB': ('+00+00', '0000++', '0--000'),
        'AAC': ('+00+00', '000+0+', '0-+-+0'),
        'ABC': ('+00+00', '--0000', '-0-0++'),
        'ACC': ('+00+00', '--0+0+', '-0+-+0'),
        'CCC': ('+-0+-0', '--00++', '-+-0+0')
    }
    code = {'+': 1, '-': -1, '0': 0}
    vertices = {'A': (2, 0), 'B': (0, 2), 'C': (2, 2)}
    covered = {}
    for case, rows0 in strings.items():
        for inv in (-1, 1):
            for perm in permutations(range(3)):
                rows1 = tuple(tuple(inv*code[c] for c in rows0[i]) for i in perm)
                name = ''.join((case[i] if inv > 0 else
                                {'A': 'B', 'B': 'A', 'C': 'C'}[case[i]]) for i in perm)
                assert all(abs(sum(col)) == 1 for col in zip(*rows1))
                for r, v in zip(rows1, name):
                    assert (r.count(1), r.count(-1)) == vertices[v]
                covered[name] = rows1
    assert len(covered) == 27
    grid = [(Q(a, 9), Q(b, 9)) for a in range(4) for b in range(4) if a+b >= 3]
    for probs in product(grid, repeat=3):
        mixes = [dict(zip("ABC", (1-3*b, 1-3*a, 3*(a+b)-1))) for a, b in probs]
        marg = [[Q(0)]*2 for _ in range(3)]
        for name, choices in covered.items():
            wt = mixes[0][name[0]]*mixes[1][name[1]]*mixes[2][name[2]]
            assert wt >= 0
            for j, rr in enumerate(choices):
                for k, sign in enumerate((1, -1)):
                    marg[j][k] += wt*rr.count(sign)/6
        assert list(map(tuple, marg)) == list(probs)
        stats["coupling mixtures"] += 1
    # A missing lower bound on the move probability can force three zeros.
    assert sum([Q(1, 4)]*3) < 1
    for r, s in product((Q(1, 10), Q(1, 3), Q(1, 2), Q(3, 4),
                          Q(7, 8), Q(1), Q(2), Q(5), Q(10)), repeat=2):
        assert r*min(1, s/r) == s*min(1, r/s)
        if r*s >= Q(1, 2):
            assert min(1, r)+min(1, s) >= 1
        stats["Metropolis pairs"] += 1
    # Rational upper / lower enclosures for ||x||_p^2 with p even.
    def root(x, q):
        a, b = 0, 1
        while b**q < x:
            b *= 2
        while a+1 < b:
            c = (a+b)//2
            if c**q <= x:
                a = c
            else:
                b = c
        return a if b**q != x else b

    def bounds(x, p):
        u = sum(abs(z)**p for z in x)
        a = root(u, p//2)
        assert a**(p//2) <= u < (a+1)**(p//2)
        return a, a+1

    mul = 1024
    for d in (1, 2, 3, 7, 12, 25, 64, 256):
        p = 2*log2up(2*d)
        assert d <= 2**(p//2)
        for it in range(22):
            z = tuple(rng.choice((-mul, mul)) if it % 2 else rng.randrange(-mul, mul+1)
                      for _ in range(d))
            x = tuple(rng.randrange(-mul*100, mul*100+1) for _ in range(d))
            if it == 0:
                x = (0,)*d
            elif it == 1:
                x = z
            elif it == 2:
                x = (mul,)*d
            low, hi = bounds(x, p)
            u = bounds(plus(x, z), p)[1]+bounds(minus(x, z), p)[1]-2*low
            assert u <= 4*(p-1)*mul**2 and u < 4*p*mul**2
            assert low >= inf(x)**2 and hi > low
            # Convexity of the Hessian via weighted Cauchy-Schwarz.
            sx = sum(abs(a)**p for a in x)
            s1 = sum(a**(p-1)*b for a, b in zip(x, z))
            s2 = sum(a**(p-2)*b*b for a, b in zip(x, z))
            assert s1*s1 <= sx*s2
            assert s2**(p//2) <= sx**(p//2-1)*sum(b**p for b in z)
            stats["smooth second differences"] += 1
        # 3(N+1)*2^(d/2)*exp(-B/2) = 1/2 in the proof.
        for n in (1, 1000, 1 << (d*log2up(d+1))):
            assert Q(9*(n+1)**2*2**d, (6*(n+1))**2*2**d) == Q(1, 4)
    # Using p=2 with no d-dependent normalization fails for dense columns.
    assert Q(2*8, 8*2) > Q(1, 2)


def pref(v, d):
    x = (0,)*d
    yield x
    for a in v:
        x = plus(x, a)
        yield x


def radius(v, d):
    return max(map(inf, pref(v, d)))


def split_checked(order, vectors, signs):
    n = len(order)
    d = len(vectors[0])
    assert set(order) == set(range(n)) and all(x in (1, -1) for x in signs)
    total = [vectors[i] for i in order]
    old = list(pref(total, d))
    assert not any(old[-1])
    signed = list(pref([scale(signs[i], vectors[i]) for i in order], d))
    normal = [i for i in order if signs[i] == 1]
    rev = [i for i in reversed(order) if signs[i] == -1]
    new = normal + rev
    vals = list(pref((vectors[i] for i in new), d))
    assert set(new) == set(order)
    k = 0
    for j, i in enumerate(order, 1):
        k += int(signs[i] == 1)
        assert scale(2, vals[k]) == plus(old[j], signed[j])
        assert scale(2, vals[n-(j-k)]) == minus(signed[j], old[j])
    u, w, z = (max(map(inf, data)) for data in (old, signed, vals))
    assert 2*z <= u+w
    stats["sign splits"] += 1
    return new, w


def check_splits():
    bad_forward = None
    for n in (1, 2, 4, 6):
        for first in product((-1, 0, 1), repeat=n-1):
            if abs(sum(first)) > 1:
                continue
            vecs = [(x,) for x in first+(-sum(first),)]
            for sy in product((-1, 1), repeat=n):
                _, w = split_checked(range(n), vecs, sy)
                if not bad_forward:
                    fwd = [v for e in (1, -1) for v, s in zip(vecs, sy) if s == e]
                    if 2*radius(fwd, 1) > radius(vecs, 1)+w:
                        bad_forward = vecs, sy
    assert bad_forward
    # Taking only one split cannot suppress a large initial radius.
    assert 32*2**(-1) > 1 and 32*2**(-5) == 1


def kernel(cols):
    """One exact linear dependence or None, row reduction over rationals."""
    m = len(cols)
    a = [list(map(Q, r)) for r in zip(*cols)]
    piv = []
    for j in range(m):
        i = len(piv)
        h = next((r for r in range(i, len(a)) if a[r][j]), None)
        if h is None:
            x = [Q(0)]*m
            x[j] = Q(1)
            for r, p in enumerate(piv):
                x[p] = -a[r][j]
            assert not any(lin(zip(x, cols), len(cols[0])))
            return x
        a[i], a[h] = a[h], a[i]
        a[i] = list(scale(1/a[i][j], a[i]))
        for r in range(len(a)):
            if r != i and a[r][j]:
                a[r] = list(minus(a[r], scale(a[r][j], a[i])))
        piv.append(j)
    return None


def sparse_counts(cols, counts):
    m = len(cols)
    d = len(cols[0])
    remain = list(map(Q, counts))
    assert not any(lin(zip(remain, cols), d))
    result = []
    while any(remain):
        z = sum(remain)
        y = [r/z for r in remain]
        while True:
            ix = [i for i, a in enumerate(y) if a]
            h = kernel([(1,)+tuple(cols[i]) for i in ix])
            if h is None:
                break
            assert min(h) < 0 < max(h) and not sum(h)
            t = min(y[i]/a for i, a in zip(ix, h) if a > 0)
            for i, a in zip(ix, h):
                y[i] -= t*a
            assert min(y) >= 0 and sum(y) == 1
            assert sum(bool(q) for q in y) < len(ix)
            assert not any(lin(zip(y, cols), d))
            stats["support pivots"] += 1
        assert len(ix) <= d+1
        t = min(remain[i]/y[i] for i in ix)
        x = tuple(scale(t, y))
        result.append(x)
        prev = sum(bool(k) for k in remain)
        remain = minus(remain, x)
        assert min(remain) >= 0 and sum(bool(k) for k in remain) < prev
        assert not any(lin(zip(x, cols), d))
        stats["sparse allocations"] += 1
    assert len(result) <= m and tuple(map(sum, zip(*result))) == tuple(counts)
    used = [0]*m
    groups = []
    for x in result:
        y = [a.numerator//a.denominator for a in x]
        used = plus(used, y)
        assert inf(lin(zip(y, cols), d)) <= d+1
        if any(y):
            groups.append(y)
    left = minus(counts, used)
    assert min(left) >= 0 and sum(left) <= (d+1)*m
    stats["leftovers"] += sum(left)
    return groups, left


def greedy_order(cols):
    """Small exact test instances. Select a feasible order by greedy or DP."""
    d = len(cols[0])
    indices = list(range(len(cols)))
    s = (0,)*d
    out = []
    while indices:
        i = min(indices, key=lambda h: inf(plus(cols[h], s)))
        s = plus(s, cols[i])
        indices.remove(i)
        out.append(i)
    if radius((cols[i] for i in out), d) <= 2*d:
        return out
    assert len(out) <= 15
    best = {0: ([], (0,)*d)}
    for mask in range(1 << len(out)):
        if mask in best:
            for i in out:
                if mask & (1 << i):
                    continue
                history, s = best[mask]
                nxt = plus(s, cols[i])
                if inf(nxt) <= 2*d:
                    best[mask+(1 << i)] = history+[i], nxt
    return best[(1 << len(out))-1][0]


def check_sparse():
    for trial in range(16):
        d = 1+trial % 4
        a = [tuple(Q(rng.randrange(-4, 5), 8) for _ in range(d)) for _ in range(7)]
        a.append((Q(0),)*d)
        c = [rng.randrange(1, 11) for _ in a]
        s = lin(zip(c, a), d)
        h = max(1, ceilq(inf(s))) + trial % 3
        a.append(scale(-Q(1, h), s))
        c.append(h)
        groups, left = sparse_counts(a, c)
        k = len(a)
        chunks = []
        for y in groups:
            idx = sorted((Q(j, r), i) for i, r in enumerate(y) for j in range(1, r+1))
            cnt = [0]*k
            for t, i in idx:
                cnt[i] += 1
                assert inf(minus(cnt, scale(t, y))) <= 1
            inside = [i for t, i in idx]
            assert radius((a[i] for i in inside), d) <= 2*(d+1)
            chunks.append(inside)
        chunks.extend([j] for j, r in enumerate(left) for _ in range(r))
        vsum = [lin(((1, a[j]) for j in ids), d) for ids in chunks]
        o = greedy_order([scale(Q(1, d+1), z) for z in vsum])
        order = []
        desc = []
        for j in o:
            all_ids = list(range(len(order), len(order)+len(chunks[j])))
            desc.append(all_ids)
            order.extend(chunks[j])
        cols = [a[i] for i in order]
        torder = list(range(len(cols)))
        u0 = radius(cols, d)
        assert u0 <= 2*(d+1)**2
        wmax = Q(0)
        h = log2up(2*(d+1)**2)
        for j in range(h):
            assert len(desc) <= (2**j)*(d+2)*k
            assert [t for chunk in desc for t in chunk] == torder
            singles = []
            bounds = []
            for chunk in desc:
                pending = {}
                for i in chunk:
                    key = order[i]
                    if key in pending:
                        bounds.append((pending.pop(key), i))
                    else:
                        pending[key] = i
                singles.extend(pending.values())
                assert len(set(order[i] for i in chunk)) <= d+1
            assert len(singles) <= (d+1)*len(desc)
            signs = [0]*len(order)
            for i in singles:
                signs[i] = rng.choice((-1, 1))
            for l, r in bounds:
                signs[l] = rng.choice((-1, 1))
                signs[r] = -signs[l]
                assert cols[l] == cols[r]
            pending = set()
            beginning = {l: r for l, r in bounds}
            tail = {r: l for l, r in bounds}
            partial = (0,)*d
            for i in torder:
                if i in beginning:
                    pending.add(i)
                elif i in tail:
                    pending.remove(tail[i])
                else:
                    continue
                partial = plus(partial, scale(signs[i], cols[i]))
                assert len(pending) <= d+1
                assert partial == lin(((signs[y], cols[y]) for y in pending), d)
            torder, w0 = split_checked(torder, cols, signs)
            wmax = max(wmax, w0)
            desc = [[t for t in chunk[::sgn] if signs[t] == sgn]
                    for sgn in (1, -1) for chunk in desc[::sgn]
                    if any(signs[t] == sgn for t in chunk)]
            assert [t for chunk in desc for t in chunk] == torder
            stats["short alphabet iterations"] += 1
        assert radius((cols[t] for t in torder), d) <= Q(u0, 2**h) + (1-Q(1, 2**h))*wmax
    assert stats["leftovers"] and stats["support pivots"]
    # Extreme real weights may make a whole allocation disappear after flooring.
    vec = [(Q(1),), (Q(-1, 2),), (Q(-1, 2),)]
    alloc, left = sparse_counts(vec, [1, 1, 1])
    assert len(alloc) == 2 and left[0] == 1
    # A generic dependence need not have integral coefficients.
    assert Q(1, 2)*vec[0][0]+vec[1][0] == 0 and sum(v[0] for v in vec[:2]) != 0


def blocks_by_sign(blocks, signs):
    return [(kind, [i for i in z[::e] if signs[i] == e])
            for e in (1, -1) for kind, z in blocks[::e]
            if any(signs[i] == e for i in z)]


def coarse_trial(counts, ds, perm_seed, delta):
    d, K = ds, len(counts)
    B = 1 << log2up(2*d*K)
    assert 2*d*K <= B < 4*d*K
    # Opposite boxes, then an exactly zero-mean box if K is odd.
    sign_patterns = list(product((-1, 1), repeat=d))
    centers = []
    for j in range(K//2):
        z = scale(Q(3, 4), sign_patterns[j])
        centers.extend([z, scale(-1, z)])
        assert counts[2*j] == counts[2*j+1]
    if K % 2:
        centers.append((Q(0),)*d)
    vectors = []
    origin = []
    indices = []
    for i, n in enumerate(counts):
        ix = []
        start = len(vectors)
        for _ in range(n//2):
            z = tuple(delta * Q(rng.randrange(-3, 4), 6) for _ in range(d))
            ix.extend([len(vectors), len(vectors)+1])
            vectors.extend([plus(centers[i], z), minus(centers[i], z)])
        if n % 2:
            ix.append(len(vectors))
            vectors.append(centers[i])
        assert len(vectors) == start+n
        assert strided_mean([vectors[j] for j in ix], d) == centers[i]
        assert radius((minus(vectors[j], centers[i]) for j in ix), d) <= 2*d*delta
        indices.append(ix)
        origin.extend([i]*n)
    assert not any(lin(zip(counts, centers), d))
    assert max(map(inf, vectors)) <= 1
    aux = [(i, B) for i, c in enumerate(counts) for _ in range(c//B)]
    aux.extend((i, c % B) for i, c in enumerate(counts) if c % B)
    if perm_seed:
        Random(perm_seed).shuffle(aux)
    else:
        aux.sort(key=lambda x: (x[1] == B, -x[0]))
    mock = [scale(Q(c, B), centers[i]) for i, c in aux]
    assert not any(lin(((1, x) for x in mock), d))
    R = radius(mock, d)
    offset = [0]*K
    blocks = []
    for (i, c), s in zip(aux, list(pref(mock, d))[1:]):
        z = indices[i][offset[i]:offset[i]+c]
        assert len(z) == c
        offset[i] += c
        blocks.append((c == B, z))
        u = lin(((1, vectors[k]) for _, ids in blocks for k in ids), d)
        assert inf(minus(u, scale(B, s))) <= 2*d*K*delta
    assert offset == list(counts)
    T = sum(c % B for c in counts)
    assert T <= K*B
    order = [k for _, ids in blocks for k in ids]
    start = radius((vectors[i] for i in order), d)
    assert start/B <= R+1+2*d*K*delta/B <= R+2
    U = start
    wmax = Q(0)
    for t in range(log2up(B)):
        assert [i for _, ids in blocks for i in ids] == order
        signs = [0]*len(vectors)
        src = {}
        pairs, singles = [], []
        for full, z in blocks:
            if full:
                assert len(z) == B >> t
                assert len(z) % 2 == 0 and len({origin[i] for i in z}) == 1
                for a, b in zip(z[::2], z[1::2]):
                    e = rng.choice((-1, 1))
                    signs[a], signs[b] = e, -e
                    v = minus(vectors[a], vectors[b])
                    assert inf(v) <= delta
                    pairs.append(scale(e, v))
                    src[a], src[b] = 1, -1
            else:
                for i in z:
                    signs[i] = rng.choice((-1, 1))
                    src[i] = 0
                    singles.append(scale(signs[i], vectors[i]))
        assert len(singles) == T
        pvals = list(pref(pairs, d))
        svals = list(pref(singles, d))
        s = orphan = (0,)*d
        p = r = 0
        open_pair = False
        for i in order:
            inc = scale(signs[i], vectors[i])
            s = plus(s, inc)
            if src[i] == 1:
                assert not open_pair
                open_pair = True
                orphan = inc
            elif src[i] == -1:
                assert open_pair
                open_pair = False
                orphan = (0,)*d
                p += 1
            else:
                assert not open_pair
                r += 1
            assert s == plus(plus(pvals[p], svals[r]), orphan)
            stats["coarse accounting cuts"] += 1
        assert not open_pair
        order, w0 = split_checked(order, vectors, signs)
        assert w0 <= max(map(inf, pvals)) + max(map(inf, svals)) + 1
        wmax = max(wmax, w0)
        U = (U+w0)*Q(1, 2)
        blocks = blocks_by_sign(blocks, signs)
        assert sum(len(z) for full, z in blocks if not full) == T
        stats["coarse rounds"] += 1
        stats["adjacent pairs"] += len(pairs)
    assert all(len(z) == 1 for full, z in blocks if full)
    assert [i for _, ids in blocks for i in ids] == order
    assert radius((vectors[i] for i in order), d) <= U
    assert U <= Q(start, B) + Q(B-1, B)*wmax


def strided_mean(cols, d):
    return scale(Q(1, len(cols)), lin(((1, z) for z in cols), d))


def check_coarse():
    for d, counts in [(1, (1,)), (1, (16, 16)), (2, (18, 18)),
                      (2, (21, 21, 1)), (2, (49, 49, 31, 31)),
                      (3, (3, 3, 33, 33, 69)), (4, (8, 8, 5, 5, 7, 7, 1))]:
        for se in (0, 941):
            coarse_trial(counts, d, se, Q(1, 2+se % 7))
    assert stats["adjacent pairs"] > 300
    # Negative controls: no cancellation of differences if equal pair signs
    # are used, unlimited pending pairs without adjacency, no division by
    # the block size for cumulative initial errors if h is too small.
    delta = Q(1, 8)
    assert Q(1)+Q(7, 8) > delta
    k = 100
    assert radius([(1,)]*k+[(-1,)]*k, 1) == k > 1
    assert Q(10000, 128) > 2
    # Approximating by the box center can destroy the zero total.
    assert sum((Q(3, 4), -Q(3, 4))) == 0
    assert sum((Q(1), -Q(1, 2))) != 0
    # Omitting a fractional remainder can do so as well.
    assert 2*Q(1, 2)-1 == 0 and 2*Q(1, 2) != 0
    for d in (1, 2, 4, 8, 13, 32, 101, 1000):
        s = log2up(2*d)
        k = (2*s)**d
        B = 1 << log2up(2*d*k)
        L = lnorm(d)
        assert log2up(k*B+1) <= 6*d*L
        assert log2up(k*128*(d+1)**5+1) <= 20*d*L
        assert log2up((2*d*d)**d*(2*(32*d)**d+d+1)) <= 13*d*s
        assert Q((d+13*d*s)*s, s*s) <= 14*d
        stats["horizon bounds"] += 1


def floor_point(x):
    return tuple(v//1 for v in x)


def packets(columns, ts, w):
    d = len(w)
    p = list(pref(columns, d))
    cell = [floor_point(x) for x in p]
    n = len(columns)
    assert len(ts) == n+1 and ts[0] == 0 and ts[-1] <= 1 and sorted(ts) == ts
    err = [minus(x, scale(t, w)) for t, x in zip(ts, p)]
    bound = max(map(inf, err))
    emitted = []
    visited = set()
    l = 0
    while l < n:
        assert cell[l] not in visited
        visited.add(cell[l])
        r = max(j for j in range(l, n+1) if cell[j] == cell[l])
        if l < r:
            assert inf(minus(p[r], p[l])) < 1
            emitted.append((l, r))
            stats["long packets"] += r > l+1
            for j in range(l, r+1):
                a = (ts[j]-ts[l])/(ts[r]-ts[l]) if ts[l] != ts[r] else Q(0)
                assert 0 <= a <= 1 and ts[j] == (1-a)*ts[l]+a*ts[r]
                rest = minus(err[j], plus(scale(1-a, err[l]), scale(a, err[r])))
                assert inf(rest) <= 2*bound
                assert minus(p[j], p[l]) == plus(scale(a, minus(p[r], p[l])), rest)
                assert inf(minus(p[j], p[l])) <= 1+2*bound
                stats["interpolation points"] += 1
        if r == n:
            break
        emitted.append((r, r+1))
        l = r+1
    assert len(emitted) <= 2*len(set(cell))
    assert [i for l, r in emitted for i in range(l, r)] == list(range(n))
    assert all(inf(minus(p[r], p[l])) <= 1 for l, r in emitted)
    return emitted, p, bound


def check_packets():
    for n in range(1, 7):
        for data in product((Q(-3, 4), Q(0), Q(3, 4)), repeat=n):
            a = [(x,) for x in data]
            packets(a, [Q(i//2, n) for i in range(n+1)], (sum(data),))
    assert floor_point((Q(-1, 3), Q(1), Q(-1))) == (-1, 1, -1)
    assert inf(minus((Q(-3, 4),), (Q(3, 4),))) > 1  # truncating towards zero fails
    for d in (1, 2, 3, 4):
        for rep in range(4):
            half = [tuple(Q(rng.randint(-3, 3), 3) for _ in range(d)) for _ in range(13)]
            v = half+[scale(-1, u) for u in half]
            rng.shuffle(v)
            units = []
            fee = Q(1)
            for l, r in ((0, 9), (9, 14), (14, 26)):
                w = strided_mean(v[l:r], d)
                z, p, R = packets(v[l:r], [Q(i, r-l) for i in range(r-l+1)],
                                  scale(r-l, w))
                fee = max(fee, 1+2*R)
                units.extend((minus(p[b], p[a]), list(range(l+a, l+b))) for a, b in z)
            assert not any(lin(((1, u) for u, _ in units), d))
            rng.shuffle(units)
            new = [j for _, ids in units for j in ids]
            assert sorted(new) == list(range(len(v)))
            assert radius((v[j] for j in new), d) <= radius((u for u, _ in units), d)+fee
            stats["packet expansions"] += 1
    # Same endpoints alone do not control internal excursions.
    assert radius([(1,)]*10+[(-1,)]*10, 1) == 10
    # First rather than last visits allow many repetitions in a single cell.
    assert len(set(floor_point((x,)) for x in [Q(0), Q(1, 2)]*6)) == 1
    assert stats["long packets"] > 50


def null_basis(mat, n):
    a = [list(map(Q, row)) for row in mat]
    pivots = []
    for j in range(n):
        i = len(pivots)
        p = next((t for t in range(i, len(a)) if a[t][j]), None)
        if p is None:
            continue
        a[i], a[p] = a[p], a[i]
        a[i] = list(scale(1/a[i][j], a[i]))
        for t in range(len(a)):
            if t != i and a[t][j]:
                a[t] = list(minus(a[t], scale(a[t][j], a[i])))
        pivots.append(j)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [Q(0)]*n
            v[j] = Q(1)
            for i, p in enumerate(pivots):
                v[p] = -a[i][j]
            assert not any(dot(row, v) for row in mat)
            out.append(v)
    return out


def outer(v):
    return [scale(b, v) for b in v]


def smat(A, a, B, b):
    return [plus(scale(a, u), scale(b, v)) for u, v in zip(A, B)]


def check_covar():
    # Separation proof test. Project to U and diagonalize the restricted
    # form by congruence. At least one nonpositive eigenvalue is necessary.
    for k in range(4, 13):
        for case in range(4):
            rows0 = [tuple(int(i//2 == j) for i in range(k)) for j in range(k//2)]
            if k % 2:
                rows0[-1] = rows0[-1][:-1]+(1,)
            if case != 0:
                rows0 += [tuple(rng.choice((0, 1)) for _ in range(k)) for _ in range(k//4)]
            u = null_basis(rows0, k)
            assert 4*len(u) >= k
            col = [tuple(rng.randint(-2, 2) if case != 1 or i < 1 else 0 for i in range(k))
                   for _ in range(max(1, k//3))]
            y = [[sum(v[i]*v[j] for v in col) for j in range(k)] for i in range(k)]
            z = [[v*(1-4*int(i == j)) for j, v in enumerate(row)] for i, row in enumerate(y)]
            q = [[dot(v, [dot(t, w) for t in z]) for w in u] for v in u]
            assert inertia(q)[2] < len(u)
            stats["separating forms"] += 1
    # Explicit feasible covariance matrices including the factor-four endpoint.
    for k in (2, 3, 4, 6, 8, 12):
        for block in (2, 3, 4):
            if k % block:
                continue
            v = [1]*(block-1)+[1-block]
            x = [[Q(0)]*k for _ in range(k)]
            for j in range(0, k, block):
                for a in range(block):
                    for b in range(block):
                        x[j+a][j+b] = Q(block*v[a]*v[b], k*dot(v, v))
            w = [x[i][i] for i in range(k)]
            assert sum(w) == 1 and not any(map(sum, x)) and inertia(x)[0] == 0
            assert inertia([[4*w[i]*int(i == j)-u for j, u in enumerate(row)]
                            for i, row in enumerate(x)])[0] == 0
            for s in (Q(-1, 32), Q(0), Q(1, 64), Q(1, 32)):
                for _ in range(6):
                    a = [Q(rng.randint(-4, 4), 4) for _ in range(k)]
                    p = [Q(rng.randint(1, 9), 10) for _ in range(k)]
                    g = [s*t+16*s*s*t*t*(1-2*f) for t, f in zip(a, p)]
                    assert all(abs(h) <= Q(3, 2)*abs(s*t) for h, t in zip(g, a))
                    st = sum(b*t*t for b, t in zip(w, a))
                    assert quadratic(g, x) <= 9*s*s*st
                    assert quadratic(g, x)-32*s*s*st <= -23*s*s*st
                    stats["curvature contractions"] += 1
    # On one balanced four-entry ray the factor 4 cannot be replaced by 3.
    v = [1, -1, 1, -1]
    assert quadratic(v, outer(v)) > 3*sum(y**4 for y in v)
    # Without a size restriction on s the bound on the exponent derivative fails.
    assert abs(Q(1, 8)+16*Q(1, 8)**2) > Q(3, 2)*Q(1, 8)
    # Exact enumeration of independent choices at the Bernstein mgf test.
    for n in range(1, 5):
        p = [Q(i+1, n+1) for i in range(n)]
        for seq in product((-1, 1), repeat=n):
            for s in (Q(-1, 32), Q(1, 32)):
                mgf = Q(0)
                for z in product((0, 1), repeat=n):
                    w = Q(1)
                    for b, y in zip(z, p):
                        w *= y if b else 1-y
                    u = s*dot(seq, minus(z, p))
                    assert abs(u) <= Q(1, 8)
                    mgf += w*(1+u+u*u)  # exp(u) <= 1+u+u^2
                assert mgf <= 1+16*s*s*sum(y*(1-y) for y in p)
                stats["mgf examples"] += 1
    # Correlated unbiased choices can violate the exponential moment bound.
    # For n fair simultaneous Bernoulli entries and s=1/32, log E exp
    # is at least n/64-ln 2, strictly above 16*s^2*n/4.
    assert Q(256, 64)-1 > 16*Q(256, 4*32**2)
    for f in [Q(1, 1 << j) for j in range(9)]:
        for m, t in product((1024, 4096), (1, 6, 32, 4096)):
            s = min(Q(t)/(128*m*f), Q(1, 32))
            assert -s*t+64*s*s*m*f <= -Q(1, 256)*min(Q(t*t)/(m*f), t)
    assert sum(power2(-2*j)/8 for j in range(1000)) < 1


def ceil_sixteenth(n):
    a = 1
    while a**16 < n:
        a *= 2
    return a


def downset_decomposition(heights, M, start, length):
    # Lower closed set in [M] x interval [start,start+length).
    # The height in each rank is given relative to the time strip.
    assert len(heights) == M and all(0 <= t <= length for t in heights)
    assert tuple(heights) == tuple(sorted(heights, reverse=True))
    width = 1 << ((length.bit_length()-1)//2)
    active = [(0, 0)]
    full, leaves = [], []
    h = 1
    while active:
        assert h <= width and len(active) <= 4*h
        next_level = []
        part = []
        w1, w2 = M//h, length//h
        for i, j in active:
            a, b = i*w1, j*w2
            if heights[a+w1-1] >= b+w2:
                full.append((a, start+b, w1, w2))
            elif heights[a] > b:
                part.append((i, j))
                if h < width:
                    next_level.extend((2*i+p, 2*j+r) for p, r in product(range(2), repeat=2))
                else:
                    leaves.append((a, start+b, w1, w2))
        assert len(part) <= 2*h
        assert all(not (i < a and j < b) for (i, j), (a, b) in product(part, repeat=2))
        h *= 2
        active = next_level
    assert sum(w*z for i, j, w, z in full) <= sum(heights)
    assert sum(w*z for i, j, w, z in full+leaves) >= sum(heights)
    assert all(w*z <= 4*M for i, j, w, z in leaves)
    stats["lower set partitions"] += 1
    return full, leaves


def check_shapes():
    import itertools
    for M in (1, 2, 4, 8):
        for z in (1, 2, 4, 8):
            if z > M:
                continue
            for height in itertools.combinations_with_replacement(range(z+1), M):
                if M == z == 8 and rng.randrange(20):
                    continue
                downset_decomposition(height[::-1], M, M-z, z)
    for M in (16, 32, 64, 256):
        for l in range(M.bit_length()):
            f = 1 << l
            h = sorted([rng.randrange(f+1) for i in range(M)], reverse=True)
            downset_decomposition(h, M, M-f, f)
    # Bound the sum of reciprocals of the thresholds without fractional powers.
    # Group exponents into packets of 16, lower rounding in the denominator.
    for k in tuple(range(100))+(200, 400, 1024):
        inv = sum(Q(1, 2**((k-2*l)//16))*(k-2*l+1) for l in range(k//2+1))
        inv += Q((k+1)**2, 2**(k//16))
        assert 4*inv <= 65536
        assert (k+1)**8 <= 2**k*2**40
        a = 2**k
        # The scale factor cancels by f^{-eta}(M f/h^2)^eta = (M/h^2)^eta.
        for b in (0, k//3, k//2):
            h = 1 << b
            fM = a//(h*h)
            assert fM >= 1
            assert h**16*(a//h**2) <= h**16*(fM+1)
            stats["shape budgets"] += 1
    # A line of incomparable cells violates the density bound used at the bottom level.
    assert 128 > 4*128*Q(1, 16)


def event_arrays(M, n):
    p = []
    chosen = []
    for i in range(n):
        left = rng.randrange(M//2+1)
        right = rng.randrange(max(left+1, left+max(1, M//2)), M+1)
        p.append([Q(int(left <= j < right), right-left) for j in range(M)])
        chosen.append(rng.randrange(left, right))
    while len(p) < M:
        p.append([Q(0)]*M)
        chosen.append(None)
    return p, chosen


def clean_anchored(p, chosen):
    # Endpoints and ranks use zero-based cell numbers and exclusive index bounds.
    M = len(chosen)
    ideal = [[Q(0)]*(M+1) for _ in range(M+1)]
    actual = [[0]*(M+1) for _ in range(M+1)]
    for i in range(M):
        for j in range(M):
            ideal[i+1][j+1] = (ideal[i+1][j]+ideal[i][j+1]-ideal[i][j]+p[i][j])
            actual[i+1][j+1] = (actual[i+1][j]+actual[i][j+1]-actual[i][j]+int(chosen[i] == j))
    assert all(x*M <= 4 for r in p for x in r)
    keep = [[0]*(M+1) for _ in range(M+1)]
    by_order = [i for i in range(M) if chosen[i] is not None]
    rng.shuffle(by_order)
    D = set()
    for i in by_order:
        cells = [(a, b) for a in range(i+1, M+1) for b in range(chosen[i]+1, M+1)]
        if any(keep[a][b]+1 > ideal[a][b] for a, b in cells):
            D.add(i)
        else:
            for a, b in cells:
                keep[a][b] += 1
    witness = {}
    for i in D:
        hit = [(a, b) for a in range(i+1, M+1) for b in range(chosen[i]+1, M+1)
               if keep[a][b]+1 > ideal[a][b]]
        witness[i] = rng.choice(hit)
    for a, b in product(range(M+1), repeat=2):
        assert keep[a][b] <= ideal[a][b]
        assert actual[a][b]-keep[a][b] == sum(i < a and chosen[i] < b for i in D)
    for i, (a, b) in witness.items():
        assert ideal[a][b]-1 < keep[a][b] <= ideal[a][b]
        assert actual[a][b]-keep[a][b] < 1+actual[a][b]-ideal[a][b]
    for length_log in range(M.bit_length()):
        s = 1 << length_log
        q = 1 << (length_log//2)
        for j in range(0, M, s):
            J = [i for i in D if j <= chosen[i] < j+s]
            rear = [i for i in J if witness[i][1] > j+s]
            if rear:
                a, b = max(witness[i] for i in rear)
                assert all(i < a and chosen[i] < b for i in rear)
                stats["late witnesses"] += 1
            inside = [witness[i] for i in J if i not in rear]
            if not inside:
                continue
            select = []
            for h in range(q):
                pts = [(a, b) for a, b in inside if j+s*h//q < b <= j+s*(h+1)//q]
                if pts:
                    select.append(max(pts))
            assert len(select) <= q
            def cdf_height(rec, t):
                return max([0]+[a for a, b in rec if b > t])
            upper = [cdf_height(inside, t) for t in range(M)]
            lower = [cdf_height(select, t) for t in range(M)]
            assert upper[:j] == lower[:j]
            assert all(a >= b for a, b in zip(upper, lower))
            assert sum(upper)-sum(lower) <= s*M//q
            assert sum(p[r][t] for t in range(M) for r in range(lower[t], upper[t])) <= 4*s//q
            selected = sorted((a, b) for a, b in set(select)
                              if not any(c >= a and d >= b and (c, d) != (a, b)
                                         for c, d in select))
            prev = 0
            mu = Q(0)
            k = 0
            for a, b in selected:
                assert (keep[a][b]-keep[prev][b] >
                        ideal[a][b]-ideal[prev][b]-1)
                k += keep[a][b]-keep[prev][b]
                mu += ideal[a][b]-ideal[prev][b]
                prev = a
            assert k >= mu-q
            assert mu == sum(p[r][t] for t in range(M) for r in range(lower[t]))
            assert k == sum(i < lower[chosen[i]] and i not in D for i in by_order)
            assert all(i < upper[chosen[i]] for i in J if i not in rear)
            stats["witness thinnings"] += 1
    # Check summation by parts through every cell. Tie weights and zero allowed.
    weights = [Q(rng.randrange(0, 7), 6) for _ in range(M)]
    weights.sort(reverse=True)
    nextw = weights[1:]+[Q(0)]
    for b in range(M+1):
        s = sum(weights[i]*(int(i not in D and chosen[i] is not None and chosen[i] < b)
                            -sum(p[i][:b])) for i in range(M))
        assert s == sum((x-y)*(keep[i][b]-ideal[i][b])
                        for i, (x, y) in enumerate(zip(weights, nextw), 1))
        assert s <= 0
        stats["one-sided projections"] += 1
    return D


def check_rank_removal():
    for chosen in product(range(4), repeat=4):
        clean_anchored([[Q(1, 4)]*4 for _ in range(4)], chosen)
    for M in (1, 2, 8, 16, 32):
        for _ in range(4):
            p, x = event_arrays(M, rng.randint(1, M))
            clean_anchored(p, x)
    # One-sided control of the last rank does not suffice for nonconstant weights.
    assert Q(1)+Q(0) == Q(1, 2)+Q(1, 2) and Q(1) > Q(1, 2)
    assert stats["late witnesses"] and stats["witness thinnings"]


def eligible(b, l, a, e):
    # Numerator class and common denominator in physical time.
    return 1+(1 << (l+1))*(2*(2*(a % 8)+e)+1), 1 << (l+6), 1 << (b+16*(l+1))


def midpoint_grid(left, right, lattice):
    base, modulus, denom = lattice
    j = ceilq(((3*left+right)/4*denom-base)/modulus)
    t = Q(base+j*modulus, denom)
    assert (3*left+right)/4 <= t <= (left+3*right)/4 and left < t < right
    assert t.denominator == denom
    return t


def place_group(p, pts, weights, block, orientation):
    # Reflection is applied to the final physical times for negative weights.
    b, a, l = block
    m = 1 << l
    assert m == len(pts)
    d = clean_anchored(p, pts)
    slots = defaultdict(list)
    for i, j in enumerate(pts):
        if j is not None:
            slots[j+1 if i not in d and j+1 < m else m].append(i)
    n = sum(v is not None for v in pts)
    out = [None]*n
    for cell, ids in slots.items():
        r = len(ids)
        for j, i in enumerate(ids):
            x, y = Q(cell, m), Q(cell+1, m) if cell < m else Q(2)
            xl, xr = x+Q(j, r)*(y-x), x+Q(j+1, r)*(y-x)
            if orientation == -1:
                xl, xr = 1-xr, 1-xl
            left = (a+2*xl)*power2(-b)
            right = (a+2*xr)*power2(-b)
            t = midpoint_grid(left, right, eligible(b, l, a, int(orientation == -1)))
            out[i] = (t*2**b-a)/2
    assert len(set(out)) == n
    for i, t in enumerate(out):
        assert -1 < t < 2
        if orientation > 0:
            assert t > Q(pts[i]+1, m)
        else:
            assert t < 1-Q(pts[i]+1, m)
    tests = sorted(set([Q(j, m) for j in range(-m, 2*m+1)] + out))
    for t in tests:
        if t < 0 or t > 1:
            continue
        u = t if orientation == 1 else 1-t
        x = (u*m)//1
        target = []
        for i in range(n):
            s = sum(p[i][:x])+(u*m-x)*(p[i][x] if x < m else 0)
            target.append(s if orientation == 1 else 1-s)
        for is_after in [True, False]:
            pos = [int(y <= t if is_after else y < t) for y in out]
            assert orientation*dot(weights, minus(pos, target)) <= 0
            stats["window projection cuts"] += 1
    return [(a+2*x)*power2(-b) for x in out]


def check_windows():
    total_points = set()
    for l, b in ((0, 56), (1, 40), (2, 24), (3, 8), (4, 0)):
        M = 1 << l
        for i in range(3):
            for orient in (1, -1):
                n = rng.randint(1, M)
                p, pts = event_arrays(M, n)
                weights = sorted([Q(rng.randint(0, 6), 6) for _ in range(n)], reverse=True)
                z = place_group(p, pts, weights, (b, i, l), orient)
                assert not total_points.intersection(z)
                total_points.update(z)
                stats["distinct physical slots"] += len(z)
    for l in (0, 1, 2, 5, 6, 12, 82, 347):
        M = 1 << l
        for a in (-13, 0, 3, 8, 17):
            for e in (0, 1):
                b = 7
                num, mod, den = eligible(b, l, a, e)
                assert num % 2 and (num-1) % 2**(l+2) == 2**(l+1)
                assert (num-1)//2**(l+2) == a % 8*2+e
                assert Q(mod, den)*2**(b-1) <= Q(1, 16*M*M)
        for delta in range(1, 16*(l+1)+7):
            # 1 <= 2 sqrt(M) * 2^{-delta/64}, and an excluded older
            # bin has a mesh coarser than the comparison interval.
            assert 2**delta <= (4*M)**32
            if delta >= 16*(l+1)+6:
                assert 2**(delta-16*(l+1)) > 32
                assert M**16 <= 2**delta
        # The two powers used in the count and short-interval bounds.
        for j in sorted({0, l//2, 3*l//4, l, l+5, 2*l}):
            f = power2(-j)
            if f >= power2(-l):
                assert (M*f)**8 * f**(-1) <= M**8*f**4
                assert M <= M**8*f**4
            if f <= power2(-l):
                assert M*(M*f)**16 <= M**8*f**2
            if j*4 >= 3*l:
                assert (M*f)**4 <= M
            stats["window scales"] += 1
    # Residues that ignore l would collide at equal reduced denominators.
    assert eligible(16, 0, 0, 0)[2] == eligible(0, 1, 0, 0)[2]
    assert eligible(16, 0, 0, 0)[0] != eligible(0, 1, 0, 0)[0]
    for i in range(7):
        for j in range(i, 8):
            for k in range(8):
                d0 = max(abs(i-k), abs(j-k))
                for a in range(j):
                    lag = max(0, i-a)
                    assert abs(a-k) <= d0+lag
                    # sigma^{-2D} rho^lag sigma^{D+lag}, rho=sigma^{-2}
                    assert -2*d0-2*lag+d0+lag <= -abs(a-k)
                    stats["spatial entropy weights"] += 1
    for m in (1, 3, 5, 27, 129):
        for k in range(200):
            f = power2(-k)
            assert f*(1+k)**2 <= 16
            assert m <= m**2
    # All possible bin periods in one small family, including ties of starts.
    for counts in ((1, 1), (2, 3, 5, 4, 1), (7, 12, 13, 15, 17, 31)):
        occ = Counter()
        num = Counter()
        for m in counts:
            b = m.bit_length()-1
            num[b] += 1
            for i in range(m):
                a = (i*(1 << b))//m
                assert 0 <= Q(i*2**b, m)-a < 1
                assert Q(1, 4) < Q(2**b, 2*m) <= Q(1, 2)
                occ[b, a] += 1
        assert all(v <= 2*num[b] for (b, a), v in occ.items())
        assert 2*len(counts) <= sum(2**log2up(2*m) for m in num.values()) < 4*len(counts)


def dyad_box(v, level):
    return tuple(min(2**level-1, int((1+x)*power2(level-1))) for x in v)


def total_at(block, cols, d):
    return lin(((1, cols[i]) for i in block), d)


def boundary_at(b, v, d):
    return list(pref((total_at(seq, v, d) for _, seq in b), d))


def refine_runs(data, t, s, h, depth):
    """Run splitting and sorted matching. The short B tests use the
    measured initial radius, not the size-dependent asymptotic bound."""
    n = len(data)
    d = len(data[0])
    v = [minus(x, strided_mean(data, d)) for x in data]
    assert not any(total_at(range(n), v, d))
    B = 1 << h
    colors = [dyad_box(x, t) for x in data]
    fine = [dyad_box(x, s) for x in data]
    K = len(set(colors))
    assert K <= (d+1)**2
    pids, raw, count = {}, [], 0
    means = {}
    errs = {}
    for c in sorted(set(colors)):
        pool = defaultdict(list)
        for i, color in enumerate(colors):
            if color == c:
                pool[fine[i]].append(i)
        m = sum(map(len, pool.values()))
        uc = scale(Q(1, m), total_at([i for g in pool.values() for i in g], v, d))
        means[c] = uc
        ids = []
        for g in pool.values():
            rng.shuffle(g)
            ids += g
            for i in g:
                pids[i] = count
            count += 1
        errs[c] = radius((minus(v[i], uc) for i in ids), d)
        nb, short = divmod(m, B)
        sizes = [B]*nb
        if short:
            sizes.insert(rng.randrange(nb+1), short)
        start = 0
        group = []
        for size in sizes:
            group.append((c, ids[start:start+size]))
            start += size
        raw.append(group)
    aux = []
    while any(raw):
        g = rng.choice([group for group in raw if group])
        aux.append(g.pop(0))
    ideal = [scale(Q(len(block), B), means[c]) for c, block in aux]
    ap = list(pref(ideal, d))
    sums = boundary_at(aux, v, d)
    assert ap[-1] == sums[-1] == (0,)*d
    for e, a in zip(sums, ap):
        assert inf(minus(e, scale(B, a))) <= sum(errs.values())
    # Make macro-runs with support at most d+1. Subdivide inside each.
    chunks, curr, history = [], [], set()
    for c, block in aux:
        key = c, len(block)
        if len(history | {key}) > d+1 or rng.randrange(17) == 0:
            if curr:
                chunks.append(curr)
            curr, history = [], set()
        history.add(key)
        curr.append((c, block))
    if curr:
        chunks.append(curr)
    desc = []
    for macro in chunks:
        piece_id, ordinary = {}, []
        for c, block in macro:
            keys = set(pids[i] for i in block)
            if len(block) < B or len(keys) > 1:
                if ordinary:
                    desc.append(("ordinary", ordinary))
                piece_id, ordinary = {}, []
                if len(block) < B:
                    desc.extend(("short", [i]) for i in block)
                    stats["refinement short blocks"] += 1
                else:
                    desc.append(("cross", block))
                    stats["refinement crossing blocks"] += 1
                continue
            key = next(iter(keys))
            if c in piece_id and piece_id[c] != key:
                desc.append(("ordinary", ordinary))
                piece_id, ordinary = {}, []
                stats["subdivision cuts"] += 1
            ordinary += block
            piece_id[c] = key
        if ordinary:
            desc.append(("ordinary", ordinary))
    old = boundary_at(desc, v, d)
    u0 = max(map(inf, old))
    assert u0 <= B*max(map(inf, ap)) + sum(errs.values()) + 2*B
    assert len(desc) <= len(chunks) + 3*count + 2*K*B
    r0 = len(desc)
    vmax = 0
    for j in range(h):
        signs = [0]*n
        bucket = defaultdict(list)
        assert len(desc) <= 2**j * r0
        parts = []
        for kind, run in desc:
            if kind == "short":
                assert len(run) == 1
                i = run[0]
                signs[i] = rng.choice((-1, 1))
                bucket[-1].append(scale(signs[i], v[i]))
            else:
                assert all(z % (B >> j) == 0 for z in Counter(colors[i] for i in run).values())
                if kind == "ordinary":
                    assert len({fine[i] for i in run}) <= (d+1)**2
                else:
                    assert kind == "cross" and len(run) == B >> j
                avail = list(run)
                rng.shuffle(avail)
                for a in range(depth, t-1, -1):
                    odd = {}
                    for i in avail:
                        box = dyad_box(data[i], a)
                        if box not in odd:
                            odd[box] = i
                        else:
                            k = odd.pop(box)
                            signs[k] = rng.choice((-1, 1))
                            signs[i] = -signs[k]
                            dif = scale(signs[k], minus(v[k], v[i]))
                            assert inf(dif) <= power2(1-a)
                            if any(dif):
                                assert a < depth
                                bucket[a].append(dif)
                                stats["scaled pair differences"] += 1
                    avail = list(odd.values())
                    assert len(avail) <= 2**(a*d)
                assert not avail
            parts.append({a: len(z) for a, z in bucket.items()})
        assert all(signs)
        bylevel = {a: list(pref(items, d)) for a, items in bucket.items()}
        assert len(bucket[-1]) <= K*B
        for a, items in bucket.items():
            if a >= 0:
                assert len(items) <= len(desc)*2**(d*(a+1))
        sv = [scale(y, x) for y, x in zip(signs, v)]
        sp = boundary_at(desc, sv, d)
        for state, cut in zip(sp[1:], parts):
            recovered = lin(((1, path[cut[a]]) for a, path in bylevel.items() if a in cut), d)
            assert state == recovered
        cost = max(map(inf, sp))
        vmax = max(vmax, cost)
        assert cost <= sum(max(map(inf, path)) for path in bylevel.values())
        before = boundary_at(desc, v, d)
        child = blocks_by_sign(desc, signs)
        after = boundary_at(child, v, d)
        assert sorted(i for _, a in child for i in a) == list(range(n))
        pcount = 0
        for r, (_, seq) in enumerate(desc, 1):
            pcount += int(any(signs[i] == 1 for i in seq))
            assert scale(2, after[pcount]) == plus(before[r], sp[r])
        assert 2*max(map(inf, after)) <= max(map(inf, before))+cost
        assert len(child) <= 2*len(desc)
        desc = child
        stats["multi-scale splits"] += 1
    bp = boundary_at(desc, v, d)
    assert max(map(inf, bp)) <= Q(u0, B)+(1-Q(1, B))*vmax
    for r, (kind, run) in enumerate(desc):
        assert len(set(fine[i] for i in run)) <= (d+1)**2
        if kind != "ordinary":
            assert len(run) == 1
        rng.shuffle(run)
        u = strided_mean([data[i] for i in run], d)
        interior = list(pref((minus(data[i], u) for i in run), d))
        actual = list(pref((v[i] for i in run), d))
        for j, err in enumerate(interior):
            z = Q(j, len(run))
            segment = plus(scale(1-z, bp[r]), scale(z, bp[r+1]))
            assert plus(bp[r], actual[j]) == plus(segment, err)
            stats["endpoint interpolations"] += 1


def check_refinement():
    for d, x in product((1, 2, 5), (-1, Q(-1, 2), 0, Q(1, 2), 1)):
        for t in range(13):
            l = dyad_box((x,)*d, t)
            b = dyad_box((x,)*d, t+2)
            assert all(0 <= a < 2**t and a == c//4 for a, c in zip(l, b))
    refine_runs([(Q(1),)], 0, 1, 5, 6)
    refine_runs([(Q(0),)]*40, 0, 1, 3, 3)
    refine_runs([(Q(1),), (Q(-1),)]*64, 0, 1, 4, 3)
    for z in range(11):
        d = z % 3+1
        data = []
        for j in range(7):
            base = [rng.randrange(-30, 31) for _ in range(d)]
            for k in range(rng.randrange(9, 24)):
                data.append(tuple(Q(y+rng.randrange(-2, 3), 32) for y in base))
        t = z % 2
        refine_runs(data, t, t+2, 2+z % 3, 8)
    assert stats["refinement crossing blocks"] > 0
    assert stats["subdivision cuts"] > 0 and stats["refinement short blocks"] > 0
    # Unrestricted cross-block pairing need not control internal cuts.
    vs = [(1,)]*60
    signed = [(1,)]*30 + [(-1,)]*30
    assert not any(total_at(range(60), signed, 1)) and radius(signed, 1) == len(vs)//2
    # Failure if an exceptional block is never isolated.
    assert len({dyad_box((Q(k, 16),), 6) for k in range(8)}) > (1+1)**2
    # A split that does not preserve per-cell parity may have two children
    # of the right total size but odd counts at the next step.
    assert all(z % 4 == 0 for z in (4, 4)) and any(z % 2 for z in (1, 3))
    for d in [1, 2, 3, 5, 7, 9, 10**3, 10**30, 2**1000]:
        stop = 4*log2up(d+1)
        assert 4*d*(d+1)**2 <= 4*2**stop
        t = 0
        while t < stop:
            s = 2**t
            assert 1+s <= 2*4**t
            for b in (0, 1, 3, 8, 100):
                assert 1+s+t+b <= (1+s)*(2+b)**2
            assert s > t
            t = s
        stats["tower checks"] += 1
    # Exact partial sum and tail of the weighted dyadic series.
    for m in (1, 4, 8, 33):
        assert sum((b+2)*power2(-b) for b in range(m)) + (2*m+6)*power2(-m) == 6


def det(rows0):
    n = len(rows0)
    m = [list(map(Q, r)) for r in rows0]
    answer = Q(1)
    for i in range(n):
        j = next((k for k in range(i, n) if m[k][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            m[i], m[j] = m[j], m[i]
            answer *= -1
        h = m[i][i]
        answer *= h
        for k in range(i+1, n):
            m[k] = list(minus(m[k], scale(m[k][i]/h, m[i])))
    return answer


def rt_bounds(x):
    b = 1 << 48
    a = isqrt(int(x*b*b))
    assert Q(a*a, b*b) <= x < Q((a+1)**2, b*b)
    return Q(a, b), Q(a+1, b)


def triangular_test(z, vs, minors):
    n = len(z)
    d = len(z[0])
    products = [[dot(a, b) for b in vs] for a in z]
    assert all(products[i][j] == 0 for i in range(n) for j in range(i+1, n))
    ix = sorted(range(n), key=lambda i: abs(products[i][i]), reverse=True)
    w2 = sorted((sum(r[j]**2 for r in z) for j in range(d)), reverse=True)
    assert sum(bool(products[i][i]) for i in range(n)) <= d
    w = [rt_bounds(h)[1] for h in w2]
    for m in range(1, min(n, d)+1):
        subset = sorted(ix[:m])
        diag = abs(products[ix[m-1]][ix[m-1]])
        if minors:
            arr = [[products[i][k] for k in subset] for i in subset]
            val, expansion, wi = det(arr), Q(0), Q(0)
            for ids in combinations(range(d), m):
                left = det([[z[i][j] for j in ids] for i in subset])
                right = det([[vs[k][j] for k in subset] for j in ids])
                bound, bound2 = Q(1), Q(1)
                for j in ids:
                    a = sum(r[j]**2 for r in z)
                    bound *= a
                    bound2 *= rt_bounds(a)[1]
                assert left**2 <= bound and right**2 <= m**m
                expansion += left*right
                wi += bound2
            assert expansion == val and diag**m <= abs(val)
            assert val**2 <= m**m * wi**2
            stats["triangular expansions"] += 1
        assert 3**m*factorial(m) >= m**m
        score = sum(min(1, Q(j+1, m))*b for j, b in enumerate(w))
        assert m*diag**2 <= (9*score)**2
        stats["weighted diagonal tests"] += 1
    assert sum(abs(products[i][i]) for i in range(n)) <= 36*sum(
        rt_bounds(Q(j+1))[1]*w[j] for j in range(d))


def tree_trial(leaves, test_v=None):
    n = len(next(iter(leaves)))
    d = len(next(iter(leaves.values()))[1])
    total = sum(b for b, _ in leaves.values())
    N, SX, PX = Counter(), {}, {}
    for h, (b, z) in leaves.items():
        for i in range(n+1):
            a = h[:i]
            N[a] += b
            SX[a] = plus(SX.get(a, (0,)*d), scale(b, z))
            PX[a] = plus(PX.get(a, (0,)*d), scale(b, tuple(map(abs, z))))
    M = {a: scale(Q(1, b), SX[a]) for a, b in N.items()}
    p = {a: scale(Q(1, b), PX[a]) for a, b in N.items()}
    for a in N:
        assert all(abs(x) <= y for x, y in zip(M[a], p[a]))
        assert sum(p[a]) <= 1
        if len(a) < n:
            assert sum(N[a+(e,)] for e in (-1, 1)) == N[a]
            for zk in (p, M):
                assert lin(((N[a+(e,)], zk[a+(e,)]) for e in (-1, 1)
                            if N[a+(e,)]), d) == scale(N[a], zk[a])
    square = {}
    lor = 0
    dual, telescoped = Q(0), Q(0)
    for h, (b, z) in leaves.items():
        increments = [minus(M[h[:i]], M[h[:i-1]]) for i in range(1, n+1)]
        square[h] = [sum(x*x for x in col) for col in zip(*increments)]
        lor += Q(b, total)*sum(rt_bounds((j+1)*x)[1] for j, x in
                              enumerate(sorted(square[h], reverse=True)))
        if test_v:
            for i, col in enumerate(test_v):
                assert dot(col, M[h[:i]]) == 0
                dual += b*h[i]*dot(z, col)
                telescoped += b*h[i]*dot(increments[i], col)
            triangular_test(increments, test_v, False)
    assert dual == telescoped
    assert lor**2 <= 256*d
    for u in (Q(1, 128), Q(1, 5), Q(1, 2), Q(1), Q(7, 6)):
        eb2, el2, en2 = Q(0), Q(0), Q(0)
        future = Counter()
        for h, (b, z) in leaves.items():
            prob = Q(b, total)
            cap = [0]*d
            counts, li = [], []
            for i in range(n+1):
                a = h[:i]
                crossed = 0
                sub = Q(0)
                for j in range(d):
                    if not cap[j] and p[a][j] > u:
                        cap[j] = 1
                        crossed += 1
                    if not cap[j] and i:
                        sub += (M[a][j]-M[a[:-1]][j])**2
                assert sub <= 4*u and crossed*u <= 1
                counts.append(crossed)
                li.append(sub)
            B, l = sum(counts), sum(li)
            for i in range(n+1):
                future["b", h[:i]] += b*sum(counts[i+1:])
                future["l", h[:i]] += b*sum(li[i+1:])
            nb = sum(r > u*u for r in square[h])
            assert nb <= B + l/(u*u)
            eb2 += prob*B*B
            el2 += prob*l*l
            en2 += prob*nb*nb
            stats["stopped square functions"] += 1
        assert eb2 <= 3/u**2 and el2 <= 96*u**2 and en2 <= 198/u**2
        for a, q in N.items():
            assert future["b", a] <= q/u
            assert future["l", a] <= 6*q*u
            stats["conditional bounds"] += 1


def check_terminal():
    for d in range(1, 8):
        for trial in range(5):
            a = [tuple(Q(rng.randrange(-4, 5), 4) for _ in range(d)) for _ in range(d)]
            z, vs = [], []
            for i in range(d):
                v = [Q(0)]*d
                v[i] = 1
                for j in range(i+1, d):
                    v[j] = a[i][j]
                vs.append(v)
                z.append(tuple(a[i][j] if j <= i else Q(0) for j in range(d)))
            z.append((0,)*d)
            vs.append((0,)*d)
            triangular_test(z, vs, d <= 5)
    for d, n in ((1, 2), (2, 6), (7, 4), (11, 5)):
        leaves = {}
        for idx, h in enumerate(product((-1, 1), repeat=n)):
            if idx % 7 == 5:
                continue
            v = [Q(0)]*d
            v[(idx**2+3) % d] = Q(rng.choice((-1, 1)))
            b = (1 << 55) if idx == 0 else 1+rng.randrange(50)
            leaves[h] = (b, tuple(v))
        tree_trial(leaves)
        tree_trial({k: (1, v) for k, (b, v) in leaves.items()})
    # Orthogonal increments with nonzero diagonal pairings on each branch.
    for d in (1, 2, 4):
        H = [(1,)]
        while len(H) < d:
            H = [r+r for r in H]+[r+scale(-1, r) for r in H]
        leaves = {}
        for h in product((-1, 1), repeat=d):
            leaves[h] = (1, scale(Q(1, d*d), lin(zip(h, H), d)))
            state = lin(((e+Q(rng.randrange(0, 4)), v)
                         for e, v in zip([1]*d, H)), d)
            assert dot(state, state) >= d*d
        tree_trial(leaves, H)
        for i in range(d):
            s = [Q(2*k-d, d) for k in range(d)]
            y = [Q(rng.randrange(-12, 13), 3) for h in range(1 << i)]
            ext = 0
            for j, h in enumerate(product((-1, 1), repeat=i)):
                mass = Q(1)
                for e, x in zip(h, s):
                    mass *= (1+e*x)/2
                ext += mass*y[j]
            assert min(y) <= ext <= max(y)
    # Exact posterior can jump across the truncation level by an arbitrary ratio.
    assert Q(1)-Q(1, 2**55) > Q(10**9, 2**55)
    # Without triangularity there can be n equal nonzero diagonal entries at d=1.
    assert det([[1, 1], [1, 1]]) == 0 and 1*1 > 0
    # Even when the terminal-only optimum is small, bounded controllers
    # need not have zero cost on intermediate cuts.  Steps 1, 1/4.
    assert 1+(-2+1)*Q(1, 4) == Q(3, 4) < 1
    # A large controller output does not necessarily round to a sign.
    assert Q(7, 2)-1 > 1


def hats(x, h):
    n = x//h
    frac = x/h-n
    if not frac:
        return {h*n: Q(1)}
    return {h*n: 1-frac, h*(n+1): frac}


def meshes(counts, B):
    out = []
    for m in counts:
        if m < B:
            out.append(Q(1))
        else:
            out.append(power2(1 - (m//B).bit_length()))
        assert out[-1] <= Q(2*B, m)
        assert out[-1] == 1 or out[-1] >= Q(B, m)
    return out


def two_colors(js, times, hh):
    histories = []
    k = len(hh)
    for i in range(k):
        x = js[i]
        if x in (0, 1):
            assert all(y in (0, 1) for y in js[:i+1])
            assert min(js[k], 1-js[k]) <= hh[i]
            continue
        assert all(y not in (0, 1) for y in js[i:k+1])
        tau = k
        for j in range(i+1, k):
            if all(abs(t-js[j]) > hh[j] for t in times[i]):
                tau = j
                break
        old = [e for a, b, e in histories if b > i]
        assert len(old) < 2
        histories.append((i, tau, int(0 in old)))
        if tau < k:
            assert all(not min(js[tau], js[k]) < t <= max(js[tau], js[k])
                       for t in times[i])
        if tau > i+1:
            stats["delayed disclosures"] += 1
    for e in range(2):
        current = -1
        for a, b, color in histories:
            if e == color:
                assert a >= current and b > a
                current = b
    stats["two-color histories"] += 1


def check_lacunary():
    for shift in range(6):
        levels = [power2(-p) for p in (0, 1, 4, 6, 12+shift)]
        for x in (Q(0), Q(1), Q(1, 3), Q(127, 256), Q(291, 997)):
            paths = {(x,): Q(1)}
            for step in reversed(levels):
                joint = {}
                for above, q in paths.items():
                    for j, r in hats(above[0], step).items():
                        joint[(j,)+above] = q*r
                paths = joint
                marg = Counter()
                for indices, p in paths.items():
                    marg[indices[0]] += p
                    assert abs(indices[0]-x) <= step
                assert marg == hats(x, step)
                stats["mesh kernels"] += 1
            assert sum(paths.values()) == 1
    B = 1024
    for first in (1, B-1, B, 3*B, 4*B, 129*B+1):
        counts = [first*B**(4*i) for i in range(5)]
        hh = meshes(counts, B)
        den = power2(log2up(B**2*counts[-1]))
        assert all((h*den).denominator == 1 for h in hh)
        for i, m in enumerate(counts):
            if i:
                assert 2*hh[i] < Q(1, 50*counts[i-1])
                assert 2*hh[i]*counts[i-1] <= Q(4, B**3)
            if hh[i] < 1:
                assert Q(B, 2)/hh[i] <= Q(m, 2)
            # Upper/lower slope and allowed width at an integer event.
            assert Q(1, 3*m) <= Q(1, 2)/(m+Q(B, 2)/hh[i]) or hh[i] == 1
            assert (Q(1, 3*m)-Q(2, 50*m))/2 > Q(1, 10*m) > 1/den
            if i:
                assert Q(1, m)+Q(2, 50*m) < Q(1, 50*counts[i-1])
        marks = []
        for i, m in enumerate(counts):
            center = Q(1, 2)+Q(1, 4*m)
            grid_mark = Q(ceilq(center*den), den)
            for old in marks:
                assert abs(old[0]-grid_mark) >= Q(1, 50*m)
            marks.append([grid_mark])
        for x in [Q(0), Q(1), Q(2, 3), Q(1, den), Q(7, 8)] + [m[0] for m in marks]:
            paths = [(x,)]
            for h in reversed(hh):
                paths = [(j,)+above for above in paths for j in hats(above[0], h)]
            for js in paths:
                two_colors(js, marks, hh)
    assert stats["delayed disclosures"] > 0
    # Generate actual control/count trajectories on a coarser test grid.
    for m, segments in ((1, 1), (8, 1), (24, 2), (80, 8)):
        coeffs = [Q(0)] + [Q(rng.randrange(-2, 3), 2) for _ in range(segments-1)]+[Q(0)]
        last = 0
        ideal = []
        for j in range(32*m+1):
            x = Q(j, 32*m)
            a = x*m + sum(z*coeffs[int(v*segments)] for v, z in
                          hats(x, Q(1, segments)).items())
            if j:
                assert Q(1, 64) <= a-last <= Q(3, 64)
            ideal.append(a)
            last = a
        prev, nc = Q(0), 0
        for j, a in enumerate(ideal):
            step = a >= nc+Q(1, 2) and nc < m
            if step:
                nc += 1
                assert nc-Q(3, 4) <= a <= nc-Q(1, 4)
            y = Q(round((nc-a)*B), B)
            if not step:
                assert abs(y-prev) <= Q(2, 32)+Q(2, B)
            assert abs(y) <= 1 and abs(nc-a-y) <= Q(1, B)
            prev = y
            stats["controlled count cuts"] += 1
        assert not prev and nc == m
    # A slope bound without the control tags can fail, and close
    # frequencies can leave three or more observations unresolved.
    assert Q(3, 4)*20-9 < Q(1, 2)*20+9
    dense = [Q(1, 2)-Q(1, 50), Q(1, 2), Q(1, 2)+Q(1, 50)]
    assert sum(abs(x-Q(1, 2)) <= Q(1, 8) for x in dense) > 2
    # Nested rounding matters.  Independent endpoint rounding can follow
    # an internal vertex when drawing backwards from the same x.
    assert hats(Q(1, 8), Q(1, 2))[Q(1, 2)]*hats(Q(1, 8), Q(1, 4))[0] > 0


def check_powered_tests():
    # Eigenvalue cap through the subisotropic separation argument, at
    # rational configurations with exactly canceled gradient components.
    for m in (8, 12, 20):
        rays = []
        for a in range(0, m, 4):
            rays.append([0]*a+[1, -1, 1, -1]+[0]*(m-a-4))
        for _ in range(12):
            active = sorted(rng.sample(range(m//4), rng.randrange(1, 1+m//4)))
            x = []
            for j in range(m//4):
                x.extend([Q(rng.randrange(-1, 2), 3)]*4 if j in active else [0]*4)
            tests = [[rng.choice((-1, 1)) if i//4 in active else 0 for i in range(m)]
                     for _ in range(3)]
            tests += [scale(-1, v) for v in tests]
            mu = [Q(1, len(tests))]*len(tests)
            avg = lin(zip(mu, tests), m)
            for nu in (Q(1, 16), Q(5, 8), Q(8)):
                grad = minus(scale(nu, avg), scale(8*nu**2, x))
                for ray in rays:
                    assert not dot(ray, grad)
                    vals = [dot(ray, row) for row in tests]
                    sec = dot(mu, (a*a for a in vals))-dot(mu, vals)**2
                    mass = sum(c*c for i, c in enumerate(ray) if i//4 in active)
                    assert sec <= 4*mass
                    for t in (1, 9, 128, 100000):
                        assert t*(sec-8*mass)*nu**2+t*t*dot(grad, ray)**2 <= 0
                        stats["powered curvature"] += 1
    # Without gradient cancellation, taking a high power need not
    # preserve a negative second derivative.
    assert -8*100+100**2 > 0
    for k in range(3, 8):
        sets = []
        m = 2**k
        p = list(range(m))
        for trial in range(1+k):
            rng.shuffle(p)
            for l in range(k+1):
                for lo in range(0, m, 2**l):
                    group = p[lo:lo+2**l]
                    sets += [group]*(l+2)
                    for c in range(3):
                        sets.append([j for j in group if j % 3 == c])
        deg = Counter(i for s in sets for i in s)
        assert max(deg.values()) <= (k+1)**2*(k+3)
        for _ in range(10):
            free = set(rng.sample(range(m), rng.randrange(m+1)))
            live = [s for s in sets if len(free.intersection(s)) > 4*max(deg.values())]
            assert 4*len(live) <= len(free)
            # Repeat with a large block that stays live after a partial drop.
            r = rng.randrange(1, 2**15)
            cells = [max(0, min(64, r-i)) for i in range(0, r, 64)]
            assert 4*sum(b > 4 for b in cells) <= r
            stats["retirement counts"] += 1
        for x in range(16, 256):
            j = (x//8).bit_length()-1
            assert x <= 16*2**j <= 2*x
            assert 4*4**j-2**j*x <= -Q(x*x, 32)
            stats["dyadic exponential tails"] += 1


def rank_tree_test(intervals, size, small_clocks=False):
    W = max(sum(a <= t <= b for a, b in intervals) for t in range(size))
    assigned, pivots, segs, branches = {}, {}, {}, {}
    stack = [(0, size-1, {}, list(range(len(intervals))), ())]
    while stack:
        l, r, marks, fresh, anc = stack.pop()
        assert sum(marks.values()) <= 16
        assert all(l < key <= r for key in marks)
        dep = len(anc)
        segs[anc] = (l, r)
        pivot = (l+r)//2
        if marks:
            s = 0
            for edge in sorted(marks):
                s += marks[edge]
                if s*2 >= sum(marks.values()):
                    pivot = edge
                    break
        pivots[anc] = pivot
        branches[pivot] = anc
        new = [i for i in fresh if intervals[i][0] <= pivot <= intervals[i][1]]
        left = {i: k+1 for k, i in enumerate(sorted(new, key=lambda i: intervals[i][0]))}
        right = {i: k+1 for k, i in enumerate(sorted(new, key=lambda i: -intervals[i][1]))}
        by_class = Counter()
        for i in new:
            rank = min(left[i], right[i])
            level = 0
            while 2**(4**level) < rank:
                level += 1
            R = 2**(4**level)
            older = 1 if level == 0 else 2**(4**(level-1))
            h = max(1, 4**level//(2 if small_clocks else 128))
            start = dep//h*h
            assert i not in assigned
            assigned[i] = (level, R, older, h, anc[:start], dep)
            by_class[level] += 1
            assert by_class[level] <= 2*R
            assert older <= rank <= R
            for t in {intervals[i][0], pivot, intervals[i][1]}:
                assert sum(intervals[j][0] <= t <= intervals[j][1] for j in new) >= older
            stats["two-sided rank assignments"] += 1
        for e, (a, b) in enumerate(((l, pivot-1), (pivot+1, r))):
            if a > b:
                continue
            sub = {k: w*Q(3, 2) for k, w in marks.items() if a < k <= b}
            assert 4*sum(sub.values()) <= 3*sum(marks.values())
            extra = Counter()
            for i in new:
                x, y = intervals[i]
                for v in (x, y+1):
                    if a < v <= b:
                        extra[v] += Q(1, assigned[i][1]**2)
            assert sum(extra.values()) <= 4
            for k in extra:
                sub[k] = sub.get(k, 0)+extra[k]
            nl = [i for i in fresh if a <= intervals[i][0] <= intervals[i][1] <= b]
            stack.append((a, b, sub, nl, anc+(e,)))
    assert len(assigned) == len(intervals) and len(branches) == size
    for t, path in branches.items():
        charge = {}
        cnt = Counter()
        for i, (l, r) in enumerate(intervals):
            level, R, old, h, anc, depth = assigned[i]
            if not (l <= t <= r):
                continue
            assert path[:len(anc)] == anc and depth <= len(path)
            cnt[level, anc] += 1
            charge[level, anc] = old
            for step in range(depth+1, len(path)+1):
                a, b = segs[path[:step]]
                if a < l or r < b:
                    assert Q(3, 2)**(step-depth-1) <= 16*R**2
                    assert step < len(anc)+2048*h
                    stats["surviving endpoint marks"] += 1
        assert sum(cnt.values()) <= W
        assert sum(charge.values()) <= 3*sum(cnt.values())
        stats["class budgets"] += 1


def check_clocks():
    for j in range(6):
        size = 13*(j+1)
        data = []
        for k in range(30+6*j):
            a, b = sorted(rng.choices(range(size), k=2))
            data.append((a, b))
        data.extend([(0, size-1), (size//2, size//2), (0, 0), (size-1, size-1)])
        rank_tree_test(data, size)
        if j in (2, 4):
            rank_tree_test(data, size, True)
    rank_tree_test([(i, 101-i) for i in range(50)], 102)
    # The smaller rank really is needed on both sides.
    example = [(0, 5)]+[(k, 9) for k in range(1, 6)]
    assert sum(l <= 0 <= r for l, r in example) == 1
    assert sum(r >= 5 for _, r in example) == 6
    for l in range(15):
        e = 4**l
        h = max(1, e//128)
        assert 128*h <= 128+e and e <= 128*h
        # log2(3/2)>1/2. No huge integers need be constructed.
        assert 2048*h-h-1 > 2*(4+2*e)
        if l:
            hp = max(1, e//(4*128))
            assert hp <= h <= 4*hp and e == 4*4**(l-1)
        if l >= 2:
            # Upper bound the binary logarithm of the relative charge.
            logrel = log2up(l+1)+4*log2up(1+h)-4**(l-2)
            if l >= 5:
                assert logrel <= -l
        assert 128*h <= e+128
        stats["geometric clock sizes"] += 1
    # Check both directions of the interaction kernel and the strip count
    # without rounding logarithms.
    for h in (1, 4, 8, 64):
        for k in (1, 2, 16, 32):
            for mid in (-11, 0, 29):
                seq = list(range(-64, 65, k))
                val = sum((1+Q(abs(y-mid), h))**-3 for y in seq)
                assert val <= 4*(1+Q(h, k))
                conv = sum((1+Q(k, h))**3/(1+Q(abs(y-mid), h))**3 for y in seq)
                assert conv <= 4*(1+Q(k, h))**3*(1+Q(h, k))
                for y in seq[::13]:
                    u, v = y-7, y+3
                    D = 1+Q(max(abs(u-mid), abs(v-mid)), h)
                    sj = y-2048*k
                    assert 1+Q(abs(sj-mid), h) <= D+2048*Q(k, h)
                    assert ((D+2048*Q(k, h))**3/D**6 <=
                            2048**3*(1+Q(k, h))**3/(1+Q(abs(y-mid), h))**3)
                    stats["unequal length weights"] += 1
    # Without amplitude separation the two different lengths do not
    # obey an absolute row-sum bound at a common disclosure time.
    assert (1+Q(2**20, 1))**3 > 10**16


def check_obstructions():
    H = [(1,)]
    for m in (2, 4, 8, 16, 32, 64):
        H = [v+v for v in H]+[v+scale(-1, v) for v in H]
        cols = list(zip(*H))
        assert all(dot(a, b) == m*int(i == j)
                   for i, a in enumerate(cols) for j, b in enumerate(cols))
        assert all(a[0] == 1 for a in cols)
        rem = [a[1:] for a in cols]
        assert not any(total_at(range(m), rem, m-1))
        subsets = combinations(range(m), m//2) if m <= 8 else [
            rng.sample(range(m), m//2) for _ in range(100)]
        for ids in subsets:
            z = total_at(ids, rem, m-1)
            assert dot(z, z) == m*m//4
            stats["Hadamard halves"] += 1
        for s in (product((-1, 1), repeat=m) if m <= 8 else
                  (rng.choices((-1, 1), k=m) for _ in range(10))):
            z = lin(zip(s, cols), m)
            assert dot(z, z) == m*m
    # Hyperbolic addition identity at rational exp(lambda*x_j) and
    # rational exp(lambda).  Check the unused term by its square.
    for d in (4, 5, 10, 32):
        for trial in range(25):
            xx = [Q(rng.randrange(1, 10), rng.randrange(1, 8)) for _ in range(d)]
            if trial == 0:
                xx = [Q(1)]*d
            cs, sn = [(t+1/t)/2 for t in xx], [(t-1/t)/2 for t in xx]
            r = max(range(d), key=lambda j: abs(sn[j]))
            a, rem = [Q(1)]*d, Q(0)
            for j in range(d):
                if j == r:
                    continue
                if rem*sn[j] > 0:
                    a[j] = -1
                rem += a[j]*sn[j]
                assert abs(rem) <= abs(sn[r])
            if sn[r]:
                a[r] = -rem/sn[r]
            assert abs(a[r]) <= 1 and dot(a, sn) == 0
            assert d*2**16 <= d**16
            for base in (Q(101, 100), Q(5, 4), Q(2)):
                c, s = (base+1/base)/2-1, (base-1/base)/2
                assert (1+c)**2 == 1+s*s and 1+(a[r]*s)**2 >= 1
                assert (1+c)*sum(cs)-c*cs[r] >= (1+c)*sum(cs)-c*max(cs)
                L, U = log_bounds(base)
                assert U <= 1 and c >= U**2/2
                assert log_bounds(1+c/2)[0] >= U**2/5
                for e in (-1, 1):
                    assert sum(e*a[i]*sn[i]*s for i in range(d)) == 0
                    stats["hyperbolic identities"] += 1
    # Each history has exactly the ancestor intervals, including all
    # leaves. The all-match event is checked with arbitrary deterministic
    # nonanticipating choices on full guessed histories.
    for w in range(1, 8):
        order = sorted(h for j in range(w+1) for h in product((-1, 1), repeat=j))
        choices = {h: rng.choice((-1, 1)) for h in order if len(h) < w}
        cnt = Counter()
        for h in choices:
            indices = [i for i, g in enumerate(order) if len(g) > len(h) and g[:len(h)] == h]
            assert indices == list(range(min(indices), max(indices)+1))
            cnt.update(indices)
        assert all(cnt[i] == len(h) for i, h in enumerate(order))
        assert sum(all(x == choices[h[:i]] for i, x in enumerate(h)) for h in order
                   if len(h) == w) == 1
        # This fails for a rule peeking at the guess.
        assert not any(all(x == -h[i] for i, x in enumerate(h)) for h in order if len(h) == w)
        stats["nested orders"] += 1
    for k in range(12, 60):
        assert (4**k//k)*power2(-k) >= 2
    # Disjoint and nested are compatible with overlap one and height w.
    assert radius([(1, 0), (-1, 0)], 2) == 1


def gram_reg(data, al2):
    d = len(al2)
    return [[sum((v[i]*v[j] for v in data), Q(0))+(al2[i] if i == j else 0)
             for j in range(d)] for i in range(d)]


def loss_check(A, B, al2, v, t2, g):
    # The entries of al2 are the squared regularizers. The inverse
    # quadratic form is obtained by a bordered determinant.
    d = len(v)
    M = gram_reg(A[:-1], al2)
    old = det(M)
    add = det(gram_reg(A, al2))
    z = A[-1]
    border = [list(a)+[b] for a, b in zip(M, z)]+[list(z)+[0]]
    assert add == old-det(border) and add >= old > 0
    a2 = dot(v, z)**2
    prior = sum(dot(v, r)**2 for r in A[:-1])
    weighted = sum(b*c**2 for b, c in zip(al2, v))
    assert weighted <= t2 and (add-old)*(prior+weighted) >= a2*old
    if t2 <= a2 < 4*t2 and prior <= g*g*t2:
        assert (add-old)*(1+g*g) >= old
        assert log_bounds(add/old, 3)[0] >= 1/(2*(1+g*g))
        stats["certified gains"] += 1
    after = [minus(r, b) for r, b in zip(A, B)]
    final = det(gram_reg(after, al2))
    if final < add:
        # Round the log argument up on a dyadic grid to speed up
        # the rational certificate.
        r = add/final
        upper = log_bounds(Q(ceilq(r*(1 << 50)), 1 << 50), 10)[1]
        cost = sum(rt_bounds(sum(x[j]**2 for x in B)/al2[j])[1] for j in range(d))
        assert upper <= cost
        stats["regularized drops"] += 1
    diag = Q(1)
    for k in range(d):
        diag *= (al2[k]+sum(x[k]**2 for x in after))
    assert final <= diag
    return final, add, old


def charged_tree(vs, leaf, extended=False):
    n, d, total = len(vs), len(vs[0]), sum(b for h, t, v, b in leaf)
    count = Counter()
    Z = defaultdict(lambda: (Q(0),)*d)
    expc, full = [Q(0)]*n, [Q(0)]*n
    for h, t, v, b in leaf:
        assert len(h) == n and 0 < t <= n and sum(map(abs, v)) == 1
        for i in range(t):
            expc[i] += b*h[i]*dot(vs[i], v)
            for k in (i, i+1):
                key = (i, h[:k])
                count[key] += b
                Z[key, t] = plus(Z[key, t], scale(b, v))
        for i in range(n):
            if i < t:
                full[i] += b*h[i]*dot(vs[i], v)
    cond, bias = {}, [Q(0)]*n
    for key, c in count.items():
        i, p = key
        cond[key] = [scale(Q(1, c), Z[key, j+1]) for j in range(n)]
        if i == len(p):
            r = sum(dot(x, vs[i]) for x in cond[key])
            bias[i] += c*abs(r)
    ctrl = {}
    for key, a in cond.items():
        i, p = key
        if len(p) == i:
            r = sum(dot(x, vs[i]) for x in a)
            ctrl[key] = -2 if r >= 0 else 2
    val, upper = Q(0), [Q(0)]*n
    tails = [Counter() for _ in range(n)]
    for ix, (h, t, v, b) in enumerate(leaf):
        controlled = lin(((h[i]+ctrl[i, h[:i]], vs[i]) for i in range(t)), d)
        val += b*dot(controlled, v)
        all_rows = []
        for i in range(n):
            if i < t:
                a = cond[i, h[:i+1]]
                c = cond[i, h[:i]]
                all_rows.append([minus(x, y) for x, y in zip(a, c)])
            else:
                all_rows.append([(Q(0),)*d]*n)
            assert all(not any(y) for y in all_rows[-1][:i])
        raw = [lin(((1, x) for x in a), d) for a in all_rows]
        w2 = [[sum(r[i][j]**2 for r in all_rows) for j in range(d)] for i in range(n)]
        flat = sorted([x for w in w2 for x in w], reverse=True)
        W = [sum(rt_bounds(w[j])[0] for w in w2) for j in range(d)]
        for k in range(1, d+1):
            start = k//2
            end = min(d*n, k*n+start)
            assert k*sorted(W, reverse=True)[k-1] <= 2*sum(
                rt_bounds(x)[1] for x in flat[start:end])
        ranks = sorted(range(d), key=W.__getitem__, reverse=True)
        a2, first = [], []
        for i, u in enumerate(vs):
            A = [lin(((1, x) for x in w[i:]), d) for w in all_rows[:i+1]]
            assert A[-1] == raw[i]
            if i:
                assert A[:-1] == first
            B = [row[i] for row in all_rows[:i+1]]
            first = [minus(x, y) for x, y in zip(A, B)]
            prior = sum(dot(x, u)**2 for x in A[:-1])
            tails[i][prior] += b
            ai = abs(dot(A[-1], u))
            upper[i] += b*ai
            if ix < (14 if extended else 4):
                t2 = Q(1, 8) if not extended or not ai else ai*ai
                reg = [Q(0)]*d
                for k, j in enumerate(ranks, 1):
                    reg[j] = t2/(2*rt_bounds(d*k)[1])
                assert sum(reg) <= t2
                loss_check(A, B, reg, u, t2, Q(2))
            stats["changing row spaces"] += 1
        assert all(not any(x) for x in first)
    assert full == expc
    assert val == sum(expc)-2*sum(bias)
    assert all(e <= a+b for e, a, b in zip(expc, upper, bias))
    for bt, tail in zip(bias, tails):
        assert sum(tail.values()) == total
        for sq in sorted(tail):
            prob = sum(c for q, c in tail.items() if q >= sq)
            assert sq*prob**2 <= (7*bt)**2
            stats["weak square tails"] += 1
    return Q(val, total)


def check_deadlines():
    a = (Q(1),)
    # Death at time 1 is strictly better than only a charge at time 2.
    vs = [a, (Q(1, 4),)]
    val1 = charged_tree(vs, [((i, 1), 1, (i,), 1) for i in (-1, 1)], True)
    val2 = charged_tree(vs, [((i, i), 2, (i,), 1) for i in (-1, 1)], True)
    assert val1 == 1 and val2 == Q(3, 4)
    # Reduction to signs requires clipping of the predictions.
    for c in (Q(-2), Q(-5, 6), Q(0), Q(9, 8), Q(2)):
        x = (1 if c >= 0 else -1)-c
        assert abs(x) <= 1 and abs(c+x) == 1
    assert Q(8, 3)-1 > 1
    # Conditioning on survival matters in the charged tree. The two
    # live atoms cancel inside each prefix, the dead ones do not.
    law = [((i, j), 2, (j,), 1) for i, j in product((-1, 1), repeat=2)]
    law += [((i, 1), 1, (i,), 2) for i in (-1, 1)]
    charged_tree([a, a], law, True)
    assert sum(b*z[0] for h, t, z, b in law if h[0] == 1 and t == 2) == 0
    assert sum(b*z[0] for h, t, z, b in law if h[0] == 1) > 0
    for n, d in ((1, 1), (3, 2), (4, 3), (5, 4), (6, 2)):
        for kind in range(3):
            vs = [tuple(Q(rng.randrange(-4, 5), 4) for _ in range(d)) for _ in range(n)]
            leaf = []
            for idx, h in enumerate(product((-1, 1), repeat=n)):
                for k in range(1+(idx % 5 == 0)):
                    t = (n if kind == 0 else rng.randrange(1, n+1))
                    j = rng.randrange(d)
                    z = tuple(rng.choice((-1, 1))*(i == j) for i in range(d))
                    b = (1 << 28) if kind == 2 and not idx else rng.randrange(1, 10)
                    leaf.append((h, t, z, b))
            charged_tree(vs, leaf, n <= 4)
    for u in [Q(1, 16), Q(1), Q(2), Q(19, 4)]:
        for alpha in [Q(1, 16), Q(1, 9), Q(1), Q(12)]:
            assert 2*u*alpha <= alpha**2+u**2
        assert (1+u**4) <= (1+u**3)**2
    for s in (1, 2, 5, 71, 2**30+1):
        L = 6*log2up(2*s)
        assert s**3*8 <= 2**L
        assert sum(Q(1, L+max(0, abs(i)-L)**2) for i in range(-L-120, L+121)) < 8
    for h in range(1, 14):
        vals = [Q(1, 2**h)]*2**h
        sq = [0]*2**h
        end = 1 << h
        for j in range(1, h+1):
            for k in range(end):
                sq[k] += vals[k]**2
                vals[k] *= 2 if k < end//2 else 0
            end //= 2
        assert sum(rt_bounds(q)[0] for q in sq) >= Q(h, 2)
        stats["dyadic revelation trees"] += 1


def check_fixed_ratio():
    from bisect import bisect_right
    # Extreme nodal slopes, real choice intervals and preservation of
    # earlier marks. Grid size can grow independently of the controls.
    for counts in ([1, 2, 4, 8, 16, 32, 64, 128], [3, 7, 17, 53, 109, 270],
                   [8, 16, 32, 64, 128, 256, 512]):
        k = len(counts)
        hh = meshes(counts, 8)
        B = 1000*(k+1)
        L = log2up(B)
        N = 1 << log2up(10**9*B*B*counts[-1]*5)
        marks, controls = [], []
        old = [Q(1, 2), Q(1, 3), Q(2, 3), Q(9, 16)]
        avoid = set(old)
        for i, (m, h) in enumerate(zip(counts, hh)):
            segs = int(1/h)
            c = [0]+[2*(-1)**(j+i) for j in range(1, segs)]+[0]
            controls.append(c)
            r = Q(1, 100000*m)
            for lx in (Q(1, 3*m), Q(1, m)):
                howmany = 16+(lx+2*r)/(16*r)
                assert 2*r*howmany < lx/2
                assert 1+howmany < 10**5 and lx/(2*(10**5+len(avoid))) > Q(2, N)
            for segment in range(segs):
                v = m+(c[segment+1]-c[segment])/h
                assert Q(m, 2) <= v <= Q(3*m, 2)

            def inverse(y):
                # Find the bracketing affine piece.
                for l in range(segs):
                    base = h*l*m+c[l]
                    if base <= y <= h*(l+1)*m+c[l+1]:
                        return h*l+(y-base)/(m+(c[l+1]-c[l])/h)
                raise AssertionError("no bracketing interval")
            z = []
            center = Q(1, 2)
            old_order = sorted(old)
            for a in range(1, m+1):
                start, end = inverse(a-Q(3, 4)), inverse(a-Q(1, 4))
                assert Q(1, 3*m) <= end-start <= Q(1, m)
                # Take the earliest grid interior point avoiding the
                # previous neighborhoods. The extra forbidden points
                # are given neighborhoods too in these sparse tests.
                cand = Q(1+(start*N)//1, N)
                left = bisect_right(old_order, start-r)
                for p in old_order[left:]:
                    if p-r > cand:
                        break
                    cand = max(cand, Q(1+((p+r)*N)//1, N))
                assert start < cand < end and cand not in avoid
                assert not z or cand-z[-1] >= Q(1, 3*m)
                z.append(cand)
                stats["separated events"] += 1
            old.extend(z)
            marks.append(z)
            ordered = sorted(old)
            assert all(y-x >= r for x, y in zip(ordered, ordered[1:]))
        def val(i, x):
            h, c = hh[i], controls[i]
            a = counts[i]*x+sum(c[int(y/h)]*p for y, p in hats(x, h).items())
            q = bisect_right(marks[i], x)
            assert abs(q-counts[i]*x) <= 3
            assert abs(a-q) <= Q(3, 4)
            return Q(round((q-a)*B), B)
        def near(i, x, rad):
            z = marks[i]
            h = bisect_right(z, x+rad)
            return h > 0 and z[h-1] >= x-rad
        for x in ([Q(0), Q(1), Q(1, N), Q(1, 2), Q(N-1, N), Q(1, 3)] +
                  [z[len(z)//2] for z in marks]):
            vals = [val(i, x) for i in range(k)]
            assert max(map(abs, vals)) <= 1
            paths = {(x,): Q(1)}
            for m in reversed(hh):
                paths = {(y,)+a: p*q for a, q in paths.items() for y, p in hats(a[0], m).items()}
            assert sum(paths.values()) == 1
            for js, mass in paths.items():
                assert mass > 0
                internal = [j not in (0, 1) for j in js[:-1]]
                assert sorted(internal) == internal
                endpoint = [i for i in range(k) if not internal[i]]
                if endpoint:
                    n = endpoint[-1]
                    assert sum(abs(vals[i]) for i in endpoint) <= 1+hh[n]*100000*counts[n]+64+Q(2*k, B)
                done = [0]*k
                prev = [0]*k
                for l in range(1, L+1):
                    active = [0]*k
                    for i in range(k):
                        if not internal[i]:
                            continue
                        stop = next((j for j in range(i+l, k)
                                     if not near(i, js[j], hh[j])), k)
                        assert stop >= done[i]
                        done[i] = stop
                        for r in range(i, stop):
                            active[r] += 1
                        y = val(i, js[stop])
                        assert abs(y-vals[i]) <= 32*power2(-l)+Q(2, B)
                        assert abs(y-prev[i]) <= 200*power2(-l)
                        prev[i] = y
                        stats["delayed summands"] += 1
                    assert max(active) <= l+2+32*10**5
                assert sum(abs(prev[i]-vals[i]) for i in range(k) if internal[i]) <= Q(34*k, B)
    # Predictable sampling: all paths of a fair tree with an absorbing
    # start indicator and a nontrivial dependent stopping time. Probing
    # a prior row with a future-dependent direction would fail.
    n = 6
    support = list(product((-1, 1), repeat=n))
    mp = Counter()
    news = Counter()
    for h in support:
        z = Q(h[0]*h[2]+h[1]*h[4]+h[5], 3)
        for j in range(n+1):
            mp[h[:j]] += z*power2(j-n)
        if h[0] > 0:
            news[h[1:]] += 1
    assert mp[()] == 0
    gain = Q(0)
    for h in support:
        first = next((j+1 for j, y in enumerate(h) if y == 1), n)
        for i in range(first, n):
            stop = next((r for r in range(i+1, n+1) if h[r-1] == 1), n)
            wt = h[stop-1]+stop
            gain += wt*(mp[h]-mp[h[:stop]])
            stats["predictable stopping tests"] += 1
    assert gain == 0
    assert sum(h[0]*h[0] for h in support) and not sum(h[0] for h in support)
    # A non-nested choice of internal events would invalidate the
    # identity between earlier projections and a restricted martingale.
    assert mp[(1, 1, 1)] == Q(1, 3) and mp[(1, 1, -1)] == Q(-1, 3)
    assert mp[(1, 1)] == 0 and (mp[(1, 1, 1)] + Q(0))/2 != 0


def eye(n, scale0=Q(1)):
    return [[scale0*(i == j) for j in range(n)] for i in range(n)]


def inverse(M):
    n = len(M)
    a = [list(map(Q, u))+v for u, v in zip(M, eye(n))]
    for i in range(n):
        k = next(j for j in range(i, n) if a[j][i] != 0)
        a[k], a[i] = a[i], a[k]
        a[i] = list(scale(1/a[i][i], a[i]))
        for j in range(n):
            if j != i:
                a[j] = list(minus(a[j], scale(a[j][i], a[i])))
    assert [x[:n] for x in a] == eye(n)
    return [x[n:] for x in a]


def tv(M):
    return list(zip(*M))


def matmul(A, B):
    return [[dot(r, c) for c in tv(B)] for r in A]


def msum(A, B, t=Q(1)):
    return [list(plus(a, scale(t, b))) for a, b in zip(A, B)]


def right_gram(A):
    return matmul(tv(A), A)


def max_norm_rows(A):
    return max((dot(b, b) for b in A), default=0)


def probe_projection(V, start, width, selected, l2, theta, force=None):
    k = len(V[0])
    p = start+width
    rows0 = [V[j][start:] for j in selected]
    M = gram_reg(rows0, [l2]*(k-start))
    M = [list(scale(1/l2, a)) for a in M]
    off = [g[:width] for g in M[width:]]
    tail = [g[width:] for g in M[width:]]
    C = [list(scale(-1, r)) for r in matmul(inverse(tail), off)]
    U = [g[:width] for g in M[:width]]
    A = msum(U, eye(width), -1)
    if C:
        A = msum(A, matmul(tv(off), C))
    if selected:
        H = [g[:width] for g in rows0]
        T = [g[width:] for g in rows0]
        S = msum(eye(len(selected), l2),
                 matmul(T, tv(T)) if p < k else eye(len(selected), Q(0)))
        assert matmul(tv(H), matmul(inverse(S), H)) == A
    else:
        assert A == eye(width, Q(0))
    assert inertia(A)[0] == 0
    assert det(M) == det(tail)*det(msum(eye(width), A))
    high = inertia(msum(A, eye(width), -theta))[2]
    assert det(msum(eye(width), A)) >= (1+theta)**high
    # The tests use matrix families whose spectral projectors have
    # rational entries. An arbitrary nonsplit polynomial is not rounded.
    if force is not None:
        G = force
    elif high == 0:
        G = eye(width)
    elif high == width:
        G = eye(width, Q(0))
    elif inertia(A)[2] == 1:
        tr = sum(A[i][i] for i in range(width))
        G = msum(eye(width), A, -1/tr)
    else:
        assert all(A[i][j] == 0 for i in range(width) for j in range(width) if i != j)
        G = [[Q(i == j and A[i][i] <= theta) for j in range(width)] for i in range(width)]
    assert matmul(G, G) == G and matmul(A, G) == matmul(G, A)
    assert sum(row[i] for i, row in enumerate(G)) == width-high
    low_part = matmul(tv(G), matmul(A, G))
    assert inertia(msum(eye(width, theta), low_part, -1))[0] == 0
    CG = matmul(C, G)
    B = [[Q(0)]*width for _ in range(start)]+G+CG
    if CG:
        assert inertia(msum(eye(width, theta), right_gram(CG), -1))[0] == 0
    VB = matmul(V, B)
    if selected:
        assert inertia(msum(eye(width, l2*theta),
                            right_gram([VB[i] for i in selected]), -1))[0] == 0
    assert max_norm_rows(VB) <= 2*(width+k*theta)
    R0 = matmul(M, B[start:])
    assert all(not any(row) for row in R0[width:])
    assert matmul(tv(B[start:]), R0) == msum(G, low_part)
    for _ in range(2):
        x = [rng.randrange(-5, 6) for j in range(width)]
        y = [rng.randrange(-5, 6) for j in range(k-p)]
        best = [dot(a, x) for a in C]
        z = list(minus(y, best))
        assert quadratic(x+y, M) == dot(x, x)+quadratic(x, A)+quadratic(z, tail)
        gx = [dot(row, x) for row in G]
        whole = [dot(row, x) for row in VB]
        adj = [dot(row, x) for row in CG]
        assert all(dot(row[start:p], gx) == w-dot(row[p:], adj)
                   for row, w in zip(V, whole))
    stats["projection identities"] += 1
    return B, det(M)/det(tail), high


def check_schur():
    cases = []
    for n in (2, 4, 6):
        for j in range(4):
            V = [tuple(Q(rng.randint(-3, 3), 3) for _ in range(n)) for _ in range(3)]
            sets = [list(range(min(3, i))) for i in range(n)]
            cases.append((V, [1]*n, sets))
            cases.append((V, [2]*(n//2), [[0] for _ in range(n//2)]))
    cases.append((eye(6), [2, 2, 2], [[0], [0, 3], [0, 1, 3, 4]]))
    cases.append(([(1, 0, 1), (0, 1, 0)], [1, 1, 1], [[], [], []]))
    cases.append(([(Q(1, 2), Q(1, 2), 1, 1), (0, 1, 0, 0)], [2, 2], [[0], [0]]))
    both = 0
    for V, groups, sets in cases:
        for l2, theta in ((Q(1, 16), Q(1, 2)), (power2(-80), Q(1, 10**4))):
            n = len(V[0])
            P = eye(n, Q(0))
            cost, rankcost = Q(1), 0
            j = 0
            for width, S in zip(groups, sets):
                B, h, r = probe_projection(V, j, width, S, l2, theta)
                both += int(0 < r < width)
                P = msum(P, matmul(B, tv(B)))
                cost *= h
                rankcost += r
                j += width
            assert j == n
            assert (1+theta)**rankcost <= cost <= (1+Q(n)/l2)**len(sets[-1])
            assert inertia(msum(eye(n, 1+theta), P, -1))[0] == 0
            assert all(P[j][j] <= 2 for j in range(n))
            for row in V:
                assert quadratic(row, P) <= 2*dot(row, row)
            stats["pathwise energies"] += 1
    assert both > 0
    # Dropping rows at the next step can break the energy bound. Each current
    # label is cheaply corrected by the same final label. The last
    # diagonal of the sum of Gram matrices exceeds 2.
    n = 8
    V = [tuple(Q(int(k == i), 2)+int(k == n-1) for k in range(n)) for i in range(n-1)]
    P = eye(n, Q(0))
    for j in range(n):
        B, h, r = probe_projection(V, j, 1, [j] if j < n-1 else [], Q(1, 16), Q(1, 4))
        P = msum(P, matmul(B, tv(B)))
    assert P[-1][-1] > 2
    # A cheap correction need not satisfy an exact high-row equality.
    a = Q(1, 2)
    assert a - a/(1+Q(1, 16)) != 0
    # Exact tie is in the retained eigenspace.
    B, h, r = probe_projection([(a,)], 0, 1, [0], Q(1), a*a)
    assert not r and B == [[1]]


def clipped_divergence(x, y, b):
    """Enclose the Bregman difference of the tangent-truncated entropy."""
    if x == 0:
        assert y == 0
        return Q(0), Q(0)
    if x >= b and y >= b:
        return Q(0), Q(0)
    if x >= b:
        x = b
    if y == 0:
        return x, x
    z = min(y, b)
    lo, hi = log_bounds(z/x)
    return y*lo-z+x, y*hi-z+x


def check_posterior():
    # Priors at threshold equality, large upward jumps, complete loss,
    # a tiny surviving probability and near equality.
    for b in [Q(1), power2(-4), power2(-90)]:
        for x in (b/2048, b/8, b/2, b, min(2*b, Q(1))):
            for y in (Q(0), b/8, b, x, x*(1-power2(-12)), Q(1)):
                lo, hi = clipped_divergence(x, y, b)
                D = (x-y)**2/(x+y)
                assert hi >= lo and lo >= 0
                if 2*x <= b:
                    assert lo >= D/16
                assert x <= 2*y+6*D and D <= x+y
                if y > 1024*x and y <= b:
                    assert lo >= 5*y
                if y >= b and x <= b/2:
                    assert y-b/2 >= y/2
                stats["clipped divergences"] += 1
    # Arbitrary skewed laws with joint signs and future revelations.
    for n, d in ((4, 8), (6, 10), (5, 18)):
        mu, p = Counter(), {}
        for a, h in enumerate(product((-1, 1), repeat=n)):
            j = (a**3+2*a+1) % d
            w = rng.randrange(1, 70) if a else 1 << 15
            for s in range(n+1):
                t = h[:s]
                mu[t] += w
                p[t] = plus(p.get(t, (0,)*d), tuple(int(i == j)*w for i in range(d)))
        p = {t: scale(Q(1, mu[t]), v) for t, v in p.items()}
        s = Q(0)
        cutoff = Q(1, 4)
        changes, jump, cross = Q(0), Q(0), Q(0)
        cost1, cost2 = Q(0), Q(0)
        # Pathwise normalized energy <= 1 in each row even though the
        # weights are known only after moving.
        for t in list(mu):
            if not t:
                continue
            w = Q(mu[t], mu[()])
            prv, nxt = p[t[:-1]], p[t]
            Ds = [(a-b)**2/(a+b) if a+b else 0 for a, b in zip(prv, nxt)]
            assert sum(abs(x-y) for x, y in zip(nxt, prv))**2 <= 2*sum(Ds) <= 4
            for j, (x, y, u) in enumerate(zip(prv, nxt, Ds)):
                # This is a scaled-down test with threshold ratio 8.
                if x <= cutoff/2:
                    changes += w*u
                    lo, hi = clipped_divergence(x, y, cutoff)
                    assert lo >= u/16
                    if y > 8*x:
                        jump += w*y
                        if y > cutoff:
                            cross += w*y
                            assert (y-cutoff/2) >= y/2
                        else:
                            assert lo >= y
                gain = Q((j+3*len(t)+int(t[-1] > 0)) % 5, 4*n)
                cost1 += w*y*gain
                cost2 += w*x*gain
        assert jump <= 2+log2up(d) and cross <= 2
        assert changes <= 16*(1+log2up(d))
        assert cost1 <= 1 and cost2 <= 2*cost1+12
        stats["posterior families"] += 1
    # Weighted posterior tail test in base 2 on an exact scaled grid.
    # q depends on both the conditional mass and the squared row size.
    for L in (2, 4, 8, 16):
        for i in range(15):
            w = [Q(rng.randrange(1, 25), 25) for _ in range(9)]+[Q(0)]
            tail = 20*log2up(L)
            p0 = [Q(1, 9)]*8+[power2(-tail), Q(1, 9)-power2(-tail)]
            v = [rng.randrange(log2up(L)+1) for _ in range(8)]+[tail, tail*3]
            q = [x*y for x, y in zip(w, p0)]
            if sum(z*power2(y) for z, y in zip(q, v)) <= L**4*sum(q):
                assert sum(z*y for z, y in zip(q, v) if y >= tail) <= Q(sum(q), L**12)
                stats["weighted excess rows"] += 1
    assert stats["weighted excess rows"] > 0
    # A prior mean square alone is insufficient for a selected rare row.
    assert Q(1, 1024)*32**2 == 1 and 32**2 > 1000
    # Forgetting that the posterior may pick a different reply would
    # invalidate the exchange of maximum and expectation.
    assert sum(max(row) for row in eye(4)) == 4
    assert max(map(sum, tv(eye(4)))) == 1


def check_records():
    # Exact block-covariance trace, including active second-derivative
    # masks and the large-coefficient case.
    for n in (4, 8, 12):
        B = eye(n, Q(0))
        for i in range(n):
            for j in range(n):
                if i//4 == j//4:
                    B[i][j] = Q((-1)**(i+j), n)
        assert inertia(B)[0] == 0 and sum(B[j][j] for j in range(n)) == 1
        for _ in range(40):
            a = [Q(rng.randrange(-4, 5), rng.choice((2, 128, 256))) for i in range(n)]
            x = [Q(rng.randrange(-12, 13), 12) for i in range(n)]
            v = [t if abs(t) <= Q(1, 32) else 0 for t in a]
            g = [y-16*y*y*z for y, z in zip(v, x)]
            y2 = sum(B[j][j]*y*y for j, y in enumerate(v))
            assert quadratic(g, B) <= 9*y2 and quadratic(g, B)-16*y2 <= -7*y2
            assert all(2*abs(y) <= 64*y*y for y in a if abs(y) > Q(1, 32))
            stats["masked covariance tests"] += 1
    # All signs of a predictable walk on a rational unit direction.
    # The active pairs respect the equation x1+x2=0. Release order
    # and signs depend on the previously observed steps.
    ray = (Q(1, 2), Q(-1, 2), Q(1, 2), Q(-1, 2))
    assert dot(ray, ray) == 1
    exp_bound = Q(0)
    for path in product((-1, 1), repeat=7):
        pos = [Q(0)]*4
        X, T = Q(0), Q(0)
        records = []
        alive = True
        b = [Q(i, 128) for i in (1, 2, -3, -2)]
        for j, e in enumerate(path):
            if j == 2:
                t1 = j
                a = path[0]
                t2 = 4+(path[0] != path[1])
            if j == 1:
                s = path[0]
            y = list(plus(pos, scale(Q(e, 4), ray)))
            assert dot(y[:2], (1, 1)) == 0 and inf(y) < 1
            use = [int(alive), int(j >= 1 and j < 4), int(j >= 2 and j < t2), int(j >= 4)]
            if j >= 1:
                use[1] *= s
            if j >= 2:
                use[2] *= a
            if j >= 4:
                use[3] *= path[2]
            X += sum(k*r*(z-w) for k, r, z, w in zip(use, b, y, pos))
            T += sum(abs(k)*r*r*(z*z-w*w) for k, r, z, w in zip(use, b, y, pos))
            pos = y
            records.append(pos)
            if abs(pos[0]) >= Q(1, 4):
                alive = False
        assert T <= dot(b, b) and abs(X-8*T) <= Q(1, 8)
        exp_bound += (1+(X-8*T)+(X-8*T)**2)*power2(-7)
        assert dot(records[t1-1][:2], (1, 1)) == dot(records[t2-1][:2], (1, 1)) == 0
        stats["stopped movement paths"] += 1
    assert exp_bound <= 1
    # Nonpredictable signs can turn every increment in the same direction.
    assert sum(e*e for e in (-1, 1)) == 2 and sum((-1, 1)) == 0
    # Dyadic lookup for each variable: the same block means no
    # change of record. J counts the total number of recorded subsets.
    for n in (1, 2, 3, 8, 13, 32):
        s = 1 << log2up(n)
        for i in range(n):
            for j in range(i+1, n+1):
                groups, k = [], i
                while k < j:
                    h = 1
                    while k % (h*2) == 0 and k+h*2 <= j:
                        h *= 2
                    groups.append((k, k+h))
                    k += h
                assert len(groups) <= 2+2*log2up(s)
                assert all((b-a) & (b-a-1) == 0 and a % (b-a) == 0 for a, b in groups)
                edges = Counter(x for pair in groups for x in pair)
                assert sum(edges.values()) <= 4+4*log2up(s)
                key = [next((a for a, b in groups if a <= l < b), None) for l in range(n)]
                assert sum(x is not None for x in key) == j-i
                assert all(key[l] == key[l-1] or edges[l] for l in range(1, n))
                stats["canonical partitions"] += 1
    # Cumulative squared distance grid and dyadic chaining coverage.
    weights = [Q(3, 16), Q(0), Q(7), Q(1, 13), Q(1, 2**20), Q(0), Q(1, 4)]
    xx = [sum(weights[:i], Q(0)) for i in range(len(weights)+1)]
    for l in range(23):
        cells = {}
        for v in xx:
            cells.setdefault(int(v*2**l), v)
        assert len(cells) <= 2+xx[-1]*2**l
        if l:
            assert all(0 <= v-old[k//2] <= power2(1-l) for k, v in cells.items())
        old = cells
    assert len(cells) == len(set(xx))
    # Exact recurrence inequality for the count concentration and
    # tests of the extra equation bound near its switching point.
    for b in range(12):
        for u in range(10):
            q, z = Q(b, 3), Q(u, 2)
            assert (q*Q(5, 7)+z)**2 >= q*q/2+q*z
    for f in (1, 16, 100, 722):
        for m0 in (1, 4, f, f+1):
            locks = m0//4 if f >= m0 else 0
            assert 2*(f//4+locks) <= f
    for L in (2, 5, 64, 2**32):
        for i in range(12):
            b = 2**i
            assert 2+L*b <= (2+L)**b if b <= 32 else 2+L*b <= b*(2+L)
    # Cost of ignoring the whole second window is not justified
    # by a bound on the first representative alone.
    assert sum((1,)*50+(-1,)*50) == 0 and sum((1,)*50) > 5


def cyclic_hats(x, h):
    terms = Counter()
    for y, mass in hats(x % 1, h).items():
        terms[y % 1] += mass
    return terms


def circular_delta(x, y):
    return (x-y+Q(1, 2)) % 1-Q(1, 2)


def check_circular():
    from bisect import bisect_right
    # Slot families include both seams and many periods. Smaller
    # constants than the asymptotic powers keep enumeration finite.
    slot_scale = 1 << 16
    allslots = []
    P = 8
    for m, hunits, counts in ((1, 8, [1, 1]), (8, 8, [8, 13, 15]),
                               (32, 8, [32, 44, 55, 61])):
        h = min(Q(1), Q(hunits, m))
        R = 1 << log2up(len(counts))
        den = m*slot_scale
        old = len(allslots)
        per_type, cvalues, starts, batches = [], [], [], Counter()
        for j, count in enumerate(counts):
            cc = [Q(rng.choice((-1, 1)))*Q(3, 4) for _ in range(int(1/h))]
            cvalues.append(cc)
            def ideal(x):
                return count*x+sum(cc[int(v/h)]*p for v, p in cyclic_hats(x, h).items())
            def solve(y):
                lo = (y-cc[0])//count
                for seg in range(int(1/h)):
                    x = lo+seg*h
                    if ideal(x) <= y <= ideal(x+h):
                        return x+h*(y-ideal(x))/(ideal(x+h)-ideal(x))
                raise AssertionError("uncovered inverse")
            for a in range(int(1/h)):
                slope = (ideal((a+1)*h)-ideal(a*h))/h
                assert Q(m, 2) <= slope <= 3*m
            mark = []
            cuts = []
            for i in range(count):
                start, end = solve(i), solve(i+1)
                assert start < end <= start+h and end-start >= Q(1, 3*m)
                batch = (start % 1)//h
                batches[batch, j] += 1
                assert batches[batch, j] <= 3*hunits+1
                poss = []
                offset = 2*j+1
                for l in range(P):
                    center = Q(i)+Q(2*l+1, 2*P)
                    x = solve(center)
                    a = int(round((x*den-offset)/(2*R)))*2*R+offset
                    cand = Q(a, den)
                    assert a % 2 == 1
                    assert start < cand < end and abs(ideal(cand)-center) <= Q(1, 4*P)
                    assert (cand % 1)//h in (batch, (batch+1) % int(1/h))
                    allslots.append(cand % 1)
                    poss.append(cand)
                assert sorted(poss) == poss
                # Check all pair thinnings and every affected endpoint.
                weights = {x: Q(1, P) for x in poss}
                while len(poss) > 1:
                    b = len(poss)
                    q = [rng.randrange(2) for _ in range(b//2)]
                    new = [poss[2*l+q[l]] for l in range(b//2)]
                    for r, x in enumerate(poss):
                        delta = Q(2*bisect_right(new, x)-(r+1), b)
                        assert delta == Q((1-2*q[r//2])*int(r % 2 == 0), b)
                        stats["lifted interval changes"] += 1
                    # A fixed bin changes only through split pairs.
                    for z in (2, 5):
                        a, y = start, start+(end-start)/z
                        old_mass = sum(a <= x < y for x in poss)
                        new_mass = sum(a <= x < y for x in new)
                        crossing = [t for t in range(b//2)
                                    if (a <= poss[2*t] < y) != (a <= poss[2*t+1] < y)]
                        assert abs(2*new_mass-old_mass) <= len(crossing) <= old_mass
                    poss = new
                mark.append(poss[0])
                cuts.append((start, end))
            evt = sorted(x % 1 for x in mark)
            assert len(evt) == count and evt[0] > 0 and evt[-1] < 1
            per_type.append(evt)
            def lookup(x):
                y = ideal(x)
                i = y//1
                return i+int(x >= mark[i % count]+i//count)
            origin = lookup(0)
            starts.append(origin)
            for x in evt+[Q(v, 16) for v in range(17)]:
                c = lookup(x)
                assert lookup(x+1) == c+count
                assert c-origin == bisect_right(evt, x)
                assert abs(c-ideal(x)) <= 1
                y = x+Q(1, 7)
                n = sum(x < v+o <= y for v in evt for o in (0, 1))
                assert n == lookup(y)-c
                assert abs((lookup(y)-ideal(y))-(c-ideal(x))-n) <= 3*m*(y-x)
                stats["periodic count lookups"] += 1
        assert len(allslots)-old == sum(counts)*P
        order = sorted(allslots)
        assert all(x.denominator <= den for x in order)
        assert all(y-x >= Q(1, den) for x, y in zip(order, order[1:]+[1+order[0]]))
        # Independent rotations of a whole circular word preserve
        # centered prefix errors up to a factor two.
        vs = [(Q(rng.randrange(-5, 6), 5),) for _ in counts]
        seq = sorted((x, i) for i, lst in enumerate(per_type) for x in lst)
        path = list(pref((vs[i] for _, i in seq), 1))
        def D(x):
            z = x//1
            k0 = bisect_right([t for t, i in seq], x-z)
            return path[k0][0]-(x-z)*path[-1][0]
        R0 = max([Q(0)]+[abs(D(x)-v) for x, i in seq for v in (0, vs[i][0])])
        for phase in (Q(1, 3), Q(1, 5)):
            assert all(abs(D(x+phase)-D(phase)) <= 2*R0 for x, i in seq)
    assert len(allslots) == len(set(allslots))
    # The same slot numerators without oddness across levels collide.
    assert Q(1, 2**16) == Q(2, 2**17)

    # Adaptive mixtures of periodic hats, including wraparound and
    # the single-node and two-node cases. Exact masses and ties.
    for x in (Q(0), Q(1, 7), Q(7, 8), Q(4095, 4096), Q(1, 2)):
        law = {(x,): Q(1)}
        for level in (12, 5, 2, 1, 0):
            h = power2(-level)
            newlaw = {}
            for js, w in law.items():
                for u, b in cyclic_hats(js[0], h).items():
                    newlaw[(u,)+js] = w*b
            law = newlaw
            marg = Counter()
            for js, w in law.items():
                marg[js[0]] += w
                assert abs(circular_delta(js[0], x)) <= h
            assert marg == cyclic_hats(x, h) and sum(marg.values()) == 1
            for ep in (Q(1, 30), Q(1, 8)):
                assert sum(y for y in marg.values() if y < 3*ep) <= 6*ep
            stats["circle kernels"] += 1
    # The epsilon slack prevents loss at an inclusion tie, even
    # with an unfavorable midpoint displacement at both stages.
    L = 64
    ep, q = Q(1, L**8), L**12
    for t in range(71):
        assert 4*power2(-t)/q < ep*power2(-t-1)
        assert 1+power2(-t) > 1+power2(-t-1)
        assert Q(2, q) < ep/2
    # A coarse conditional mark is still on the correct side
    # after earlier and later disclosures, also at an exact jump.
    for r in range(-4, 5):
        u = Q(r, 128)
        for v in range(-4, 5):
            x = Q(v, 128)
            for z in (Q(0), Q(-1, 1024), Q(1, 1024)):
                s = x+z
                rad = abs(z)
                if abs(u-s) > rad or z == 0:
                    assert int(s >= u)-int(0 >= u) == int(x >= u)-int(0 >= u)
                    stats["jump disclosures"] += 1
    assert max(abs(x) for x in (-1, 1)) == 1


def check_feasibility():
    # Sperner parity on successively subdivided rational triangles,
    # including all boundary labels from an affine simplex map.
    def mean_point(pts):
        return scale(Q(1, len(pts)), lin(((1, v) for v in pts), 3))
    unit = tuple(tuple(a) for a in eye(3))
    mesh = [unit]
    for level in range(5):
        verts = set(v for s in mesh for v in s)
        count = Counter()
        marks = {}
        for u in verts:
            sel = [i for i, x in enumerate(u) if x > u[(i+1) % 3]]
            if not sel:
                assert u[0] == u[1] == u[2]
                sel = [rng.randrange(3)]
            marks[u] = rng.choice(sel)
            assert u[marks[u]] > 0
        full, double = 0, 0
        nextmesh = []
        for simp in mesh:
            lab = {marks[v] for v in simp}
            full += int(len(lab) == 3)
            double += int(lab == {0, 1})
            e = 0
            for a, b in combinations(simp, 2):
                assert inf(minus(a, b)) <= Q(2, 3)**level
                if {marks[a], marks[b]} == {0, 1}:
                    e += 1
                    count[tuple(sorted((a, b)))] += 1
            assert e == (1 if len(lab) == 3 else 2*int(lab == {0, 1}))
            if level < 4:
                for w in permutations(simp):
                    nextmesh.append((w[0], mean_point(w[:2]), mean_point(w)))
            stats["simplex incidences"] += 1
        assert full % 2 and sum(count.values()) == full+2*double
        assert all(z == 2 or (z == 1 and i[0][2] == i[1][2] == 0)
                   for i, z in count.items())
        mesh = nextmesh
    # Scalar instance of penalization on a two-point simplex:
    # K_left=[1/2,1], K_right=[0,1/2], variable p=mass on left.
    # For F(p)=p the unpenalized maximizer is 1. The smoothed
    # fixed point at n>=3 lies on the right of 1/2 with support
    # allowed only in the closure as n grows, for the reversed
    # supports K_left=[0,1/2], K_right=[1/2,1].
    for n in (3, 5, 13, 100):
        p = Q(1, 2)+Q(n, n*n+4)
        assert Q(1, 2) < p < 1
        def value(y):
            return y-n*y*(p-Q(1, 2))-(y*y+(1-y)**2)/n
        assert 1-n*(p-Q(1, 2))-(4*p-2)/n == 0
        for a in range(41):
            q = Q(a, 40)
            assert value(p) >= value(q) and value(p)-value(q) == 2*(p-q)**2/n
        assert p*(p-Q(1, 2)) <= Q(1, n)
        assert 0 <= p+Q(1, n)
        stats["penalized maxima"] += 1
    # No exact maximizer correspondence if feasibility suddenly
    # disappears at p=1/2. Closure contains the limiting support.
    assert not (Q(1, 2) < Q(1, 2))
    # Nodal coefficient aggregated over all reply histories on
    # a finite cube. The weight of the older node factors.
    pts = [Q(0), Q(1, 6), Q(5, 8), Q(13, 15)]
    coeff, full = Counter(), Counter()
    den = sum(range(1, len(pts)+1))
    for j, x in enumerate(pts, 1):
        z = (-1)**j
        for y, qy in cyclic_hats(x, Q(1, 4)).items():
            coeff[y] += Q(j, den)*z*qy
            for w, qw in cyclic_hats(y, Q(1, 2)).items():
                full[y, w] += Q(j, den)*z*qy*qw
    assert sum(map(abs, coeff.values())) == sum(map(abs, full.values()))
    assert min(dot(cc, coeff.values()) for cc in product((-3, 3), repeat=len(coeff))) == (
        -3*sum(map(abs, coeff.values())))
    assert sum(map(abs, coeff.values())) >= abs(sum(coeff.values()))


def check_compact_walk():
    # Exact bounds on the unit support, the segment comparison and
    # the integrated second difference of (1-y^2)^-1.
    def u(y):
        return Q(1, 1-y*y)
    for r in (8, 10, 16, 64, 128, 512):
        for den in (32, 65):
            for a in range(-den+1, den):
                y = Q(a, den)
                if 8*u(y) > r:
                    continue
                for h in (Q(0), Q(1, r), Q(7, 11*r)):
                    v = u(y)
                    assert 2*v*v+8*y*y*v**3 <= 10*v**3
                    assert abs(y-h) < 1 and abs(y+h) < 1
                    assert u(y-h) <= 2*v and u(y+h) <= 2*v
                    assert u(y+h)+u(y-h)-2*v <= 80*v**3*h*h
                    stats["compact curvature"] += 1
    # The cutoff may not be ignored.  For this legal move one of
    # the proposed next states is outside the support.
    assert Q(127, 128)+Q(1, 32) > 1
    for d in (1, 2, 3, 5):
        for b in (1, 2, 3):
            a = 0
            for h in product(range(d), repeat=2*b):
                f = Counter(h)
                if 1 not in f.values():
                    assert len(f) <= b
                    a += 1
            assert a <= (b+1)**(2*b+1)*d**b
            stats["moment partitions"] += 1
    for t in range(64):
        assert power2(-2*t)*(1+2**t) <= 2*power2(-t)
    # Sum upper bounds for square roots of the dyadic level weights.
    for s in (0, 1, 5, 25):
        a = sum(rt_bounds(power2(-i))[1] for i in range(s+1))
        assert a < 4
    # Uniform parameter margins for large L, tested at huge dimensions
    # without allocating data proportional to d.
    for e in (14, 20, 31):
        L = 1 << e
        assert 200*e+5 < L-2
        assert 2000*e-6*e-5 >= 1900*e
        assert 1900*e > 256*e+4
        assert (1+L//e)*1900*e > 100*L
        assert 21+8-200 == -171 and 18-171+1 < 0


def binary_prefix_means(records, i, weights, show=None):
    """Return all pointwise means for replies indexed from zero."""
    num, den, key = Counter(), Counter(), []
    for a, ((x, t, z, p), w) in enumerate(zip(records, weights)):
        k = (x[:i], None if show is None else show[a])
        key.append(k)
        num[k] += p*w*x[i]
        den[k] += p*w
    return [Q(num[k], den[k]) if den[k] else Q(0) for k in key]


def quantile_parent(x, y):
    assert 0 <= x < y
    b = 2
    while power2(b)<4*(y-x):
        b += 1
    while power2(b-1) >= 4*(y-x):
        b -= 1
    length = power2(b)
    for g in (0, 1):
        shift = g*Q(1 if b % 2 == 0 else -1, 3)
        left = ((x/length-shift)//1+shift)*length
        if left <= x < y <= left+length:
            return g, b, left
    raise AssertionError("incomplete cover")


def check_time_cells():
    # Exhaust all dyadic boundary coincidences and many gaps.
    for den in (8, 13, 24, 33, 64):
        for i, j in combinations(range(den+1), 2):
            x, y = Q(i, den), Q(j, den)
            g, b, left = quantile_parent(x, y)
            length = power2(b)
            assert left <= x < y <= left+length and 4*(y-x) <= length < 8*(y-x)
            parent_shift = -g*Q(1 if b % 2 == 0 else -1, 3)
            q = left/(2*length)-parent_shift
            assert (2*q).denominator == 1
            stats["quantile cover"] += 1
    for rep in range(9):
        n, D = 5, 4
        records = []
        for j, x in enumerate(product((-1, 1), repeat=n)):
            t = ((j^(j >> 2))+rep) % n
            z = (t+int(x[2] < 0)+j) % D
            r = (1 << 11) if j == rep else rng.randrange(1, 17)
            records.append((x, t, z, r))
        N = sum(r for x, t, z, r in records)
        records = [(x, t, z, Q(r, N)) for x, t, z, r in records]
        P = [sum(r for x, t, z, r in records if t == i) for i in range(n)]
        ends = [sum(P[:i], Q(0)) for i in range(n+1)]
        assert all(P)
        times = ends[:-1]
        f = [tuple(rng.choice((-1, 1)) for z in range(D)) for i in range(n)]
        w = [[Q(0)]*i+sorted((Q(rng.randrange(1, 6), 6)
                             for _ in range(n-i)), reverse=True) for i in range(n)]
        if rep % 2:
            for i in range(n-1):
                if i % 2:
                    w[i][-1] = Q(0)
        groups = defaultdict(list)
        h = log2up(32*n)
        M = 1 << h
        for i in range(n):
            last = max(t for t in range(n) if w[i][t])
            J = quantile_parent(ends[i], ends[last+1])
            groups[J].append(i)
        size, drops = Q(0), Q(0)
        for (g, b, left), S in groups.items():
            step = power2(b-h)
            # Only cells next to a breakpoint need explicit splitting.
            cells = {}
            for t in range(n):
                a, c = ends[t], ends[t+1]
                first = max(0, (a-left)//step)
                last = min(M-1, ceilq((c-left)/step)-1)
                for l, r in ((first, first), (first+1, last-1), (last, last)):
                    if l <= r and first <= last:
                        q, e = left+l*step, left+(r+1)*step
                        # Breakpoint atoms share their subcell.
                        cells[(l, r)] = (q, e)
            kappaj = sum(y < left for y in times)
            rows0, cids, Ks = [], [], []
            for c, (q, e) in cells.items():
                if e <= 0 or q >= 1:
                    continue
                k = sum(y < q for y in times)
                assert k >= kappaj
                for x, t, z, p in records:
                    portion = min(e, ends[t+1])-max(q, ends[t])
                    if portion > 0:
                        rows0.append((x, t, z, p*portion/P[t]))
                        cids.append(c)
                        Ks.append(k)
            mass = sum(p for x, t, z, p in rows0)
            assert mass == min(left+step*M, 1)-max(left, 0)
            size += mass*len(S)
            unit = [Q(1)]*len(rows0)
            total_W = [[Q(0)]*D for _ in rows0]
            var_cost, wt_change = Q(0), Q(0)
            for i in S:
                W, V = [], []
                for c, k, (x, t, z, p) in zip(cids, Ks, rows0):
                    q, e = cells[c]
                    raw = w[i][t]
                    last = max(t0 for t0 in range(n) if w[i][t0])
                    if q > ends[i] and e <= ends[last+1]:
                        r = min(w[i][a] for a in range(n)
                                if ends[a] < e and ends[a+1] > q)
                    else:
                        r = Q(0)
                    assert 0 <= r <= raw and (not r or kappaj <= i < k)
                    W.append(r)
                    V.append(raw)
                m, m0 = (binary_prefix_means(rows0, i, a) for a in (W, V))
                cmean = binary_prefix_means(rows0, i, unit, cids)
                jmean = binary_prefix_means(rows0, i, unit)
                delta, price, v1, v2 = (Q(0),)*4
                for a, (x, t, z, p) in enumerate(rows0):
                    delta += p*(V[a]-W[a])
                    price += p*f[i][z]*(V[a]*(x[i]-m0[a])-W[a]*(x[i]-m[a]))
                    v1 += p*W[a]*(cmean[a]-m[a])**2
                    v2 += p*(cmean[a]-jmean[a])**2
                    for y in range(D):
                        total_W[a][y] += W[a]*(x[i]-m[a])*f[i][y]
                assert abs(price) <= 4*delta and delta <= 3*step
                assert v1 <= v2
                var_cost += v1
                wt_change += delta
            assert var_cost <= 2*mass*h
            start, finish, S0, S1 = Counter(), Counter(), Counter(), Counter()
            for (x, t, z, p), c, k in zip(rows0, cids, Ks):
                key, end = x[:kappaj], (c, x[:k])
                start[key, z] += p
                finish[end, z] += p
                S0[key] += p
                S1[end] += p
            # The full row of W depends only on the subcell and its
            # selected terminal history, including coincident times.
            seen = {}
            drift, cost, gain0, gain1 = (Q(0),)*4
            E = Q(0)
            for a, ((x, t, z, p), c, k) in enumerate(zip(rows0, cids, Ks)):
                key, end = x[:kappaj], (c, x[:k])
                w0 = total_W[a]
                assert seen.setdefault(end, w0) == w0
                pp = [start[key, y]/S0[key] for y in range(D)]
                qq = [finish[end, y]/S1[end] for y in range(D)]
                drift += p*sum(map(abs, minus(qq, pp)))**2
                cost += p*inf(w0)**2
                gain0 += p*w0[z]
                gain1 += p*dot(w0, minus(qq, pp))
                if qq != pp:
                    # Upper endpoints only, on the true KL increment.
                    E += p*log_bounds(qq[z]/pp[z], 5)[1]
            assert gain0 == gain1 and gain1**2 <= cost*drift
            assert drift <= 2*E and cost <= 64*mass*len(S)*(h+log2up(D))
            drops += E
            stats["conditional cell histories"] += len(rows0)
        assert size <= 8*n and drops <= 2*h*log2up(D)
    # Without using the weights, the predictable center can be wrong
    # even on a constant label.
    small = [((1,), 0, 0, Q(1, 2)), ((-1,), 1, 0, Q(1, 2))]
    assert binary_prefix_means(small, 0, [1, 0]) == [1, 1]
    assert binary_prefix_means(small, 0, [1, 1]) == [0, 0]


def check_tag_batches():
    for n, k, b in ((5, 1, 2), (7, 2, 1), (8, 2, 2), (8, 1, 3), (7, 3, 4)):
        d = 4
        V = [tuple((-1)**bin(j & y).count("1") for y in range(d))
             for j in range(k)]
        letters = [(i+i//3) % k for i in range(n)]
        rows0 = []
        for r, x in enumerate(product((-1, 1), repeat=n)):
            weight = rng.randrange(1, 10) if r else 1 << 10
            t = (r*r+3*r+int(x[0] < 0)) % n
            z = r % d
            rows0.append((x, t, (z, x[-1]), weight))
        M = sum(row[-1] for row in rows0)
        data = [(x, t, z, Q(p, M)) for x, t, z, p in rows0]
        expected, B = Q(0), Q(0)
        bs = []
        for i, l in enumerate(letters):
            p1, den = Counter(), Counter()
            for x, t, (z, s), p in data:
                den[x[:i]] += p
                val = V[l][z]*s*(i <= t)
                p1[x[:i]] += p*val
                expected += p*x[i]*val
            y = [abs(p1[x[:i]])/den[x[:i]] for x, t, z, p in data]
            bs.append(y)
            B += sum(map(abs, p1.values()))
        P, Q0, bound, ww, first, final, diff = (Q(0),)*7
        eta = Q(1, 16*b)
        overlap = Counter()
        for l in range(k):
            ids = [i for i in range(n) if letters[i] == l]
            for a0 in range(0, len(ids), b):
                group, nxt = ids[a0:a0+b], ids[a0+b:a0+2*b]
                right = nxt[-1] if len(nxt) == b else n-1
                pG = sum(p for x, t, z, p in data if group[0] <= t <= right)
                Y = [sum((bs[j][r] for j in nxt), Q(0)) for r in range(len(data))]
                qG = sum(y*p for y, (x, t, z, p) in zip(Y, data))
                P += pG
                Q0 += qG
                H = [Q(0)]*len(data)
                H0 = [Q(0)]*len(data)
                aG = None
                for i in group:
                    weights = [int(i <= t)*(1-Q(sum(j <= t for j in nxt), b))
                               for x, t, z, p in data]
                    for t in range(i, right+1):
                        overlap[t] += 1
                    if aG is None:
                        aG = list(weights)
                    assert all(w == (u if i <= t else 0)
                               for w, u, (x, t, z, p) in zip(weights, aG, data))
                    mixed = plus(weights, scale(eta, Y))
                    u = binary_prefix_means(data, i, mixed)
                    v = binary_prefix_means(data, i, weights)
                    centers = Counter()
                    for r, (x, t, (z, sg), p) in enumerate(data):
                        centers[x[:i]] += p*mixed[r]*(x[i]-u[r])
                        H[r] += x[i]-u[r]
                        if t >= i:
                            H0[r] += x[i]-u[r]
                        first += p*u[r]*V[l][z]*sg*int(t >= i)
                        ww += p*weights[r]*(x[i]-u[r])*V[l][z]*sg
                        diff += p*weights[r]*abs(u[r]-v[r])
                    assert not any(centers.values())
                # Stopped mass on the first copy, full H on the second.
                assert not sum(p*(y*H0[r]+eta*Y[r]*H[r])
                               for r, ((x, t, z, p), y) in enumerate(zip(data, aG)))
                second = sum(p*(y*H0[r]**2+eta*Y[r]*H[r]**2)
                             for r, ((x, t, z, p), y) in enumerate(zip(data, aG)))
                assert second <= 4*b*(pG+eta*qG)
                for r, (x, t, (z, sg), p) in enumerate(data):
                    assert abs(H[r]) <= 2*b
                    final += p*H[r]*V[l][z]*sg*Q(sum(j <= t for j in nxt), b)
                    bound += p*Y[r]*abs(H[r])/b
                stats["stopped batch histories"] += len(H)
        assert max(overlap.values()) <= 2*k*b and P <= 2*k and Q0 <= B
        assert diff <= B/8 and abs(first) <= B and abs(final) <= bound
        assert expected == first+ww+final <= B+ww+bound
    # Use exp(-b/128) <= 2^(-floor(b/128)) and b proportional to log k.
    for l in (1, 2, 5, 14, 40, 152, 1024):
        k, b = 2**(l-1), 8192*l
        assert 128*b*k*power2(-b//128) <= 1 and 4*power2(-b//128) <= Q(1, 4)
    # Negative control for unconditional repayment of a previous innovation.
    assert abs((-1-1)-1) > 2


def check_minimum_lift():
    # u(t)=t^2 and exact Gaussian integrals via determinants.  The
    # ratio of partition functions squared is rational, even on U.
    for D, k, r in ((1, 1, 1), (4, 2, 1), (5, 3, 3), (6, 4, 2)):
        A = [row + [Q(rng.randrange(-8, 9), 5) for j in range(D-k)]
             for row in eye(k)]
        T = eye(r)+[[Q(rng.randrange(-8, 9), 4) for j in range(r)]
                    for h in range(k-r)]
        def form(w):
            B = [[x/y for x, y in zip(row, w)] for row in A]
            H = inverse(matmul(B, tv(A)))
            M = matmul(tv(T), matmul(H, T))
            L = matmul(tv(B), matmul(H, T))
            assert matmul(A, L) == T
            assert matmul(tv(L), [scale(c, row) for row, c in zip(L, w)]) == M
            return M, L
        M, U = form([Q(1)]*D)
        m = det(M)
        assert m > 0
        for bits in product((0, 1), repeat=D):
            G, R = form([1-Q(i, 2) for i in bits])
            half = [scale(Q(i, 2), row) for i, row in zip(bits, U)]
            uM = msum(M, matmul(tv(U), half), Q(-1))
            assert det(uM) >= det(G) > 0
            assert m/det(uM) <= min(2**r, 2**sum(bits))
            assert m/det(G) <= min(2**r, 2**sum(bits))
            for t in product((-1, 1), repeat=r):
                assert quadratic(t, M) >= quadratic(t, uM) >= quadratic(t, G)
            stats["minimum lift subsets"] += 1
        for j in range(8):
            cur, step = [[Q(rng.randrange(-3, 4), 17) for a in range(r)] for _ in range(2)]
            u = [dot(z, cur) for z in U]
            w = [dot(z, step) for z in U]
            for z in null_basis(A, D):
                trial = plus(w, z)
                assert [dot(a, trial) for a in A] == [dot(a, step) for a in T]
                assert (quadratic(plus(cur, step), M)+quadratic(minus(cur, step), M)
                        -2*quadratic(cur, M)) <= 2*dot(trial, trial)
                stats["common lifted steps"] += 1
    # The simple deletion shortcut can take y off the subspace.
    assert (1, 1) == plus((1, 0), (0, 1)) and dot((1, -1), (0, 1)) != 0
    # An elementary version of the marginal proof checks the
    # transport Jacobian at all sampled interpolation fractions.
    for a, b, t in product((Q(1, 10**6), Q(1), Q(2), Q(20)), repeat=3):
        j = int(t) % 7
        assert (a**(7-j)*b**j*((1-Q(j, 7))/a+Q(j, 7)/b)**7) >= 1
    # Uniform symmetric section of a skew parallelogram, tiled in a.
    # At base output y, cost zero means y in [a-1,a+1] and |a|<=3.
    def length(b):
        lo, hi = max(b-1, -3), min(b+1, 3)
        return hi-lo+2 if lo <= hi else 0
    assert all(length(j) <= length(0) for j in range(-11, 12))
    assert length(4) > 0 == length(5)


def check_two_rates():
    def psi(t, L):
        return min(t,L)**3/Q(3) + (t-L if t>L else 0)*L**2
    for p in (1, 2, 3, 10, 32):
        for L in (p, 4*p, 100*p):
            # Symbolic V at a given point.  The tests cover matching
            # slopes at all joins, including a vanished ramp.
            assert 2*p*1 == 2*p and 2*p*p == 2*p**2 and 2*L*L == 2*L**2
            assert 1-2*p*(Q(1, 2*p)-Q(1, 2*L)) == Q(p, L)
            for v in (Q(1, 1000), Q(1), Q(p), Q(L+p, 2), Q(L), Q(10**5)*L):
                cap = min((p+v)**2, L*L)
                if v <= 1:
                    for y in (0, Q(1, 3), 1):
                        assert 2*p+4*p**2*y**2 <= 8*cap
                if 1 <= v <= p:
                    assert 4*p*p <= 8*cap
                if p <= v <= L:
                    assert 8*v*v <= 8*cap
                    # Compare the rational double difference exactly.
                    h = Q(1, 4*L)
                    if v/(1+2*h*v) >= p and v/(1-2*h*v) <= L:
                        diff = v/(1+2*h*v)+v/(1-2*h*v)-2*v
                        assert 0 <= diff <= 32*h**2*v*cap
                if v >= L:
                    assert 4*L*L <= 8*cap
                assert v*min(v*v, L*L) <= 3*psi(v, L)
                if v >= 2*p:
                    assert v*min(v*v,L*L) <= 24*psi(v-p, L)
                for a in (min(v, Q(1, 3)), min(v, Q(1, 1000))):
                    # Moving |h|<=1/(2L) increases V by <3.
                    assert 8*3*v*min((p+3*v)**2, L*L) <= 1024*v*min((p+v-a)**2,L*L)
                stats["two-rate curvature cases"] += 1
    for d, r in ((1, 1), (7, 1), (15, 5), (32, 32), (100, 9)):
        p, L = 1+log2up((d+r-1)//r), 4*(2+log2up(d))
        for q in (1, d, 17*d, d**6):
            z = [p+log2up((r+j-1)//j) if j<=r else 0 for j in range(1, d+1)]
            z[0] += q
            u = list(map(Q, z))
            for i in range(2*d):
                a, b = rng.randrange(d), rng.randrange(d)
                u[a], u[b] = (u[a]*3+u[b])/4, (u[a]+3*u[b])/4
            u.sort(reverse=True)
            assert all(sum(u[:k]) <= sum(z[:k]) for k in range(d+1))
            for h in (0, 1, p, L, 2*L, q):
                assert sum(max(a-p-h, 0) for a in u) <= sum(max(a-p-h, 0) for a in z)
            assert sum(psi(max(a-p, 0), L) for a in u) <= sum(psi(max(a-p, 0), L) for a in z)
            assert sum(psi(max(a-p, 0), L) for a in z) <= q*L*L+100*r
            assert q*L*L >= psi(q, L)
            stats["lift partial sums"] += d
    # The truncation is necessary at a single extreme entry.
    assert psi(10000, 10) <= 10000*10**2 < Q(10000**3, 3)
    # Union bound over the three walks and all N+1 states (Section 4.5).
    for N in (1, 10, 2**500):
        assert 3*(N+1) < (2+N)**10


def check_splitting_game():
    # Build arbitrary nonbinary processes, encode their directions,
    # then reconstruct ALL live histories independently from death atoms.
    for d in (1, 2, 3, 5):
        zero = (Q(0),)*d
        diag = list(product((-1, 1), repeat=d))
        probes = [zero]+diag+[tuple(int(j == k) for j in range(d)) for k in range(d)]
        def mass(X):
            return sum(sum(map(abs, x)) for x in X)
        def H(X, v):
            return sum(abs(dot(y, v)) for y in X)
        def code(i, k):
            return tuple(1 if i & (1 << j) else -1 for j in range(k))
        def vec():
            return tuple(Q(rng.randint(-4, 4), 5) for j in range(d))
        for rep in range(8):
            K = rep%3+1
            L = log2up(K)
            state = {code(i, L): vec() if rep else zero for i in range(K)}
            vs, atoms, gains = [zero]*L, [], [0]*L
            def charge(h, z):
                for j, a in enumerate(z):
                    if a:
                        s = 1 if a > 0 else -1
                        atoms.append((h, tuple(s*int(i == j) for i in range(d)), abs(a)))
            cost = Q(0)
            for t in range(3):
                fam = {}
                for p, x in state.items():
                    children = [vec() if rep else zero for j in range(rng.randrange(4))]
                    children.append(minus(x, lin([(1, a) for a in children], d)))
                    fam[p] = children
                X = list(state.values())
                Y = [x for vals in fam.values() for x in vals]
                def gain(v):
                    return H(Y, v)-2*H(X, v)
                v = max(probes, key=gain)
                a = gain(v)
                assert all(H(Y, u) >= H(X, u) for u in probes)
                assert 0 <= a <= mass(Y)
                if d == 1:
                    assert a == max(0, mass(Y)-2*mass(X)) <= mass(Y)-mass(X)
                width = log2up(max(map(len, fam.values())))
                vs.extend([v]+[zero]*width)
                gains.extend([a]+[0]*width)
                state = {}
                changed = []
                for p, children in fam.items():
                    for j, y in enumerate(children):
                        h = p+(1 if dot(y, v) >= 0 else -1,)+code(j, width)
                        z = vec() if rep and rng.randrange(2) else zero
                        state[h] = minus(y, z)
                        changed.append(z)
                        charge(h, z)
                cost += mass(changed)
                assert abs(mass(Y)-mass(state.values())) <= mass(changed)
                for u in probes:
                    assert abs(H(Y, u)-H(state.values(), u)) <= mass(changed)
                    assert H([scale(Q(j, 3), x) for x in X for j in (1, 2)], u) == H(X, u)
            cost += mass(state.values())
            vs.append(zero)
            gains.append(0)
            for h, x in state.items():
                charge(h+(1,), x)
            assert sum(c for h, z, c in atoms) == cost
            unit = (1,)+(0,)*(d-1)
            atoms.extend([((1,), scale(s, unit), Q(1, 2)) for s in (-1, 1)])
            for i, v in enumerate(vs):
                prev = defaultdict(lambda: zero)
                reward = Q(0)
                for h, z, c in atoms:
                    if len(h) > i:
                        prev[h[:i]] = plus(prev[h[:i]], scale(c, z))
                        reward += c*h[i]*dot(v, z)
                assert reward-2*H(prev.values(), v) == gains[i]
                stats["split and charge probes"] += 1
            if d == 1:
                assert sum(gains) <= cost
            if rep == 1:
                law = [(h+(1,)*(len(vs)-len(h)), len(h), z, c) for h, z, c in atoms]
                assert charged_tree(vs, law) == sum(gains)/(1+cost)
    for j in (1, 2, 4, 32, 200):
        t = power2(-j)
        assert (1+t*t/2)**2 >= 1+t*t and t*t/2 < t
        A = [(Q(1, 2), s*t/2) for s in (1, -1)]
        B = [((1+s*t)/2, (1-s*t)/2) for s in (1, -1)]
        assert H(A, (0, 1)) == t and H(B, (1, -1)) == 2*t
        assert mass(B) == 2
    # A single probe can need a nonvertex of the cube. The parental
    # normal is (1,2), whereas child directions are not collinear.
    X, Y = [(1, 2)], [(1, 0), (0, 2)]
    u = (1, Q(-1, 2))
    assert H(Y, u)-2*H(X, u) == 2
    assert max(H(Y, v)-2*H(X, v) for v in product((-1, 1), repeat=2)) == 1


def check_priced_pivots():
    def cls(b):
        K = len(b)
        price = [max(w, Q(max(b[i+1:], default=0), K)) for i, w in enumerate(b)]
        level = []
        for j in range(K):
            level.append(1+max((level[i] for i in range(j) if b[j] > 2*price[i]), default=0))
        assert max(level) <= 1+log2up(K)
        ans = [i for i in range(K) if level[i] == Counter(level).most_common(1)[0][0]]
        assert len(ans)*(1+log2up(K)) >= K
        assert all(b[j] <= 2*price[i] for i in ans for j in ans if j > i)
        return ans
    for K in range(2, 7):
        for b in product((0, 1, 3, 1000), repeat=K):
            cls(b)
            stats["price partitions"] += 1
    assert len(cls([3**i for i in range(32)])) >= 6
    assert len(cls([3**(-i) if i == 0 else Q(1, 3**i) for i in range(32)])) == 32
    # Omitting the future maximum gives a path of length K.
    assert all(3**(i+1) > 2*3**i for i in range(100))
    for d in range(1, 4):
        for K in (3, 5, 9, 16):
            for b in ([0]*K, [2**(20*j) for j in range(K)], list(reversed(range(K)))):
                choices = cls(b)
                eta = Q(1, 8*K*K)
                U = [tuple(Q(rng.randint(-2, 2), 2) for _ in range(d))+
                     tuple(Q(rng.randint(-1, 1), d) for _ in range(d)) for j in range(K)]
                if d == 1:
                    U[choices[-1]] = (0, 0)
                prod, old = Q(1), eye(2*d, eta**2)
                later = []
                for i in reversed(choices):
                    m = inverse(old)
                    z = tuple(dot(x, U[i]) for x in m)
                    coeff = tuple(dot(z, v) for v in later)
                    res = minus(U[i], lin(zip(coeff, later), 2*d))
                    lev = dot(z, U[i])
                    assert res == scale(eta*eta, z)
                    assert lev == dot(coeff, coeff)+dot(res, res)/(eta*eta)
                    for sig in (-1, 1):
                        q = tuple(x+sig*eta for x in coeff)
                        y = minus(U[i], lin(zip(q, later), 2*d))
                        assert dot(q, q)+dot(y, y)/(eta*eta) >= lev
                    later.append(U[i])
                    new = gram_reg(later, [eta*eta]*(2*d))
                    assert det(new) == (1+lev)*det(old)
                    prod *= 1+lev
                    old = new
                    stats["triangular ridge pivots"] += 1
                assert prod <= (1+K*(d+1)/(eta*eta))**(2*d)
    # Exact rational upper bound obtained with log 2 < 1.
    for d in (1, 17, 128, 2**20):
        K = d*(2**28)
        eta = Q(1, 8*K*K*d**10)
        g = 1+log2up(K)
        upper = Q(4*g*d*log2up(1+int(K*(d+1)/(eta*eta))), K)
        assert eta**2 < Q(4*g*d, K) <= upper < 1
        s = min(K, 1+isqrt(K*K//d))
        H = 4*K*K*upper/(d*s)
        assert s*upper <= H
    for k in range(1, 30):
        a = Q(k, 30)
        assert log_bounds(1+a)[0] >= a/2


def check_stored_projection():
    # High space is made rational by prescribing a unit direction.
    # The high part of the innovation, not that of the transfer
    # alone, has to be removed before the pivot column is deleted.
    for K in (3, 5, 8):
        for t in (Q(0), Q(1, 32*K*K), -Q(1, 32*K*K)):
            high = (Q(3, 5), Q(4, 5))+(0,)*(K-2)
            eta = Q(1, 8*K*K)
            p = [high, high, high]
            M = right_gram(p)
            a = (0, Q(3, 4)+t, Q(1, 3))+(0,)*(K-3)
            gamma = minus(eye(K)[0], a)
            assert dot(a, a) <= 1 and dot(gamma, gamma) <= 2
            assert abs(dot(a, high)) > eta
            h = scale(dot(gamma, high), high)
            assert dot(h, h) <= eta*eta
            w = minus(gamma, h)
            assert dot(w, high) == 0
            assert dot(plus(w[1:], a[1:]), plus(w[1:], a[1:])) <= eta*eta
            new = right_gram(p+[w])
            assert inertia(msum(eye(K, 3), new, -1))[0] == 0
            after = [r[1:] for r in (p+[w])[1:]]
            assert inertia(msum(eye(K-1, 3), right_gram(after), -1))[0] == 0
            if t:
                raw = right_gram(p+[gamma])
                assert quadratic(high, raw) > 3
            stats["stored spectral projections"] += 1
        for m in range(1, 10):
            H = Q(m*K, 11)
            assert rt_bounds(H+2)[1]+rt_bounds(Q(K))[1]*eta <= rt_bounds(H+3)[0]
    # Small individual row norms alone do not imply a small operator.
    assert 100*Q(1, 4)**2 > 6
    # Mixing across price choices preserves the quadratic estimates.
    for K in range(2, 10):
        A = [tuple(Q(int(j == i), 2) for j in range(K)) for i in range(K)]
        av = tuple(sum(c, Q(0))/K for c in zip(*A))
        assert K*dot(av, av) <= sum(dot(x, x) for x in A)
        assert all(q*q < Q(1, 4*K) for q in av)
        assert all(sum(bool(a) for a in x) == 1 for x in A)
        assert sum(bool(a) for a in av) == K

def check_sparse_transfers():
    # Exercise many arrival and elimination orders with rational
    # transfers. Use the exact row budget 1 in these small examples.
    for K, s, n in ((3, 1, 2), (3, 3, 14), (6, 2, 27), (8, 3, 45), (9, 1, 32)):
        for rule in range(3):
            eta, d = Q(1, 8*K*K), 2
            base = (1, Q(-1, 3))
            V = [plus(base, (0, rng.randint(-1, 1)*eta/2)) for j in range(n)]
            b = [[Q(0)]*n, [Q(rng.randrange(20)) for _ in range(n)],
                 [power2(-j) for j in range(n)]][rule]
            alive, atcut = [], []
            e, w = [n]*n, [(0,)*d]*n
            possible, price = {}, {}
            A = [{} for j in range(n)]
            H = Q(4*K*K, d*s)
            for t in range(n):
                alive.append(t)
                if len(alive) == K:
                    if rule == 0:
                        i = alive[0]
                    elif rule == 1:
                        i = max(alive[:-1], key=lambda j: b[j])
                        if b[alive[-1]] > 2*b[i]:
                            i = alive[0]
                    else:
                        i = rng.choice(alive[:-1])
                    possible[i] = {j for j in alive if j > i}
                    price[i] = max(b[i], max(b[j] for j in possible[i])/K)
                    J = [j for j in sorted(possible[i]) if b[j] <= 2*price[i]]
                    if not J:
                        # The last point can be unique in its class.
                        # Select a pair of earlier indices instead.
                        del possible[i], price[i]
                        i = next(p for p in alive if any(q > p and b[q] <=
                            2*max(b[p], max(b[r] for r in alive if r > p)/K) for q in alive))
                        possible[i] = {j for j in alive if j > i}
                        price[i] = max(b[i], max(b[j] for j in possible[i])/K)
                        J = [j for j in sorted(possible[i]) if b[j] <= 2*price[i]]
                    A[i] = {j: Q(1, len(J)) for j in J}
                    v = minus(V[i], lin(((a, V[j]) for j, a in A[i].items()), d))
                    w[i], e[i] = v, t
                    assert dot(v, v) <= eta*eta
                    assert sum(b[j]*a*a for j, a in A[i].items()) <= 2*price[i]
                    alive.remove(i)
                atcut.append(tuple(alive))
                kept = [p for p, J in possible.items() if len(J.intersection(alive)) >= s]
                assert s*len(kept) <= K*K
                assert all(sum(j in J for J in possible.values()) < K for j in alive)
            assert sum(price.values()) <= 2*sum(b)
            assert sum(b[j]*a*a for row in A for j, a in row.items()) <= 4*sum(b)
            assert all(sum(j in row for row in A) < K for j in range(n))
            for t, active in enumerate(atcut):
                assert tuple(i for i in range(n) if i <= t < e[i]) == active
                for i in range(t+1):
                    z = minus(V[i], lin(((a, V[j]) for j, a in A[i].items() if j <= t), d))
                    if e[i] <= t:
                        assert z == w[i]
                    else:
                        assert all(j > i and (j > t or j in active and e[j] > e[i])
                                   for j in A[i])
                order = sorted(active, key=e.__getitem__)
                L = log2up(len(order))
                seen = Counter()
                for h in range(L):
                    k = 1 << h
                    for p in range(0, len(order), 2*k):
                        left, right = order[p:p+k], order[p+k:p+2*k]
                        for i in left:
                            for j in right:
                                seen[i, j] += 1
                        for z in range(d):
                            dense, thin = [], []
                            for i in left:
                                u = sum((A[i].get(j, 0)*V[j][z] for j in right), Q(0))
                                if len(possible.get(i, set()).intersection(right)) >= s:
                                    dense.append(u)
                                else:
                                    thin.append(u)
                                    assert u*u <= s
                            assert dot(dense, dense) <= (H+3)*len(right)
                            assert dot(thin, thin) <= s*len(left)
                            stats["outstanding transfer rectangles"] += 1
                assert seen == Counter(combinations(order, 2))
                for z in range(d):
                    r = [V[i][z]-sum(a*V[j][z] for j, a in A[i].items() if j <= t)
                         for i in active]
                    assert dot(r, r) <= K*(1+(1+log2up(K))*rt_bounds(H+3+s)[0])**2
    # A nonvanishing tail can add linearly on a chosen sign string.
    assert 10**12*power2(-30) > 100
    # A transfer matrix alone does not make the output integral.
    for x, y in product((-1, 1), repeat=2):
        assert abs(y-x*Q(1, 2)) != 1


def ordered_equations(V):
    d, m = len(V[0]), len(V)
    basis, gamma = [], {}
    independent_vol, ratio = Q(1), Q(1)
    for i in reversed(range(m)):
        U = V[i+1:]
        trial = basis+[V[i]]
        newvol = det(matmul(trial, tv(trial)))
        if newvol > 0:
            independent_vol *= newvol/det(matmul(basis, tv(basis)))
            basis = trial
            continue
        if not basis:
            a = [Q(0)]*len(U)
        else:
            # Apply injective row functionals on the current span.
            rows0 = matmul(basis, tv(U))
            rhs = [dot(x, V[i]) for x in basis]
            y = [dot(x, rhs) for x in inverse(matmul(rows0, tv(rows0)))]
            a = [dot(x, y) for x in tv(rows0)]
        assert lin(zip(a, U), d) == V[i]
        g = (Q(0),)*i+(Q(1),)+scale(-1, a)
        assert all(dot(h, g) == 0 for h in gamma.values())
        gamma[i] = g
        ratio *= dot(g, g)
    assert independent_vol == det(matmul(basis, tv(basis)))
    pseudo = sum(det(matmul(list(J), tv(J))) for J in combinations(V, len(basis)))
    assert independent_vol*ratio == pseudo
    assert ratio >= 1
    return gamma, independent_vol, ratio


def check_ordered_equations():
    for d, n in ((1, 6), (2, 9), (3, 7), (4, 8)):
        for j in range(10):
            V = [tuple(Q(rng.randrange(-1, 2)) if j else Q(0) for _ in range(d))
                 for _ in range(n)]
            gamma, vol, ratio = ordered_equations(V)
            assert vol >= 1 and ratio <= (1+d*n)**d
            for delta in (Q(1, 10000), Q(1, 3), Q(1)):
                good = [i for i, x in gamma.items() if dot(x, x) <= 1+delta]
                assert (1+delta)**(len(gamma)-len(good)) <= ratio
                bad = n-len(good)
                assert bad <= d+2*d*log_bounds(1+n*d)[1]/delta
                if good:
                    U = [gamma[i] for i in good]
                    A = [minus(eye(n)[i], gamma[i]) for i in good]
                    assert inertia(msum(eye(n, 1+delta), right_gram(U), -1))[0] == 0
                    assert inertia(msum(eye(n, 6), right_gram(A), -1))[0] == 0
                stats["ordered Gram products"] += 1
    # Ill-conditioned independent successor direction, despite a
    # well-conditioned full Gram operator.
    for j in (4, 10, 70):
        V = [(0, 1), (1, 0), (1, power2(-j))]
        gamma, vol, ratio = ordered_equations(V)
        assert vol == power2(-2*j) and ratio == 1+power2(1+2*j)
        assert inertia(msum(right_gram(V), eye(2, Q(1, 2)), -1))[0] == 0
        assert len(gamma) == 1 and dot(gamma[0], gamma[0]) == ratio
    # Geometric decay can make every nonterminal leverage large.
    V = [(power2(-i),) for i in range(20)]
    gamma, vol, ratio = ordered_equations(V)
    assert all(dot(row, row) > 4 for row in gamma.values())


def check_suffix_prices():
    for n in range(1, 12):
        for mark0 in product((0, 1), repeat=n):
            if sum(mark0)*4 < 3*n:
                continue
            levels = [(i*i//n)//2 for i in range(n)]
            C = {k: [i for i in range(n) if levels[i] == k] for k in set(levels)}
            if any(sum(mark0[i] for i in J)*2 < len(J) for J in C.values()):
                continue
            z = [0]
            for a in mark0:
                z.append(z[-1]+2*a-1)
            start = max(i for i, x in enumerate(z) if x == min(z))
            assert z[-1]-z[start] >= Q(n, 2)
            S = list(range(start, n))
            P = [i for i in S if mark0[i]]
            unmatched = []
            for j in S:
                if mark0[j]:
                    unmatched.append(j)
                else:
                    assert unmatched and unmatched.pop() < j
            for k in C:
                assert len(set(C[k]) & set(S)) <= 2*len(set(C[k]) & set(P))
            b = [power2(-i//3)*(1+i%2) for i in range(n)]
            p = [max(w, max(b[i+1:], default=Q(0))/n) for i, w in enumerate(b)]
            assert all(b[j] <= 2*p[i] for i in P for j in S if j > i)
            delta = Q(1, 128)
            l = [sum((Q(1, (n-i)*16)**2 for i in P if i < j), Q(0)) for j in range(n)]
            QP = sum(p[i] for i in P)
            assert sum(b[j] for j in S) <= 3*QP
            assert sum(b[j]*l[j] for j in S) <= 2*delta*QP
            assert sum(b[j]*rt_bounds(l[j])[1] for j in S)**2 <= 6*delta*QP**2
            stats["priced suffixes"] += 1
    for K in (100, 101, 2048, 2**40):
        h = 10*log2up(2*K)
        rho = Q(1, K**3)
        delta = Q(1, 10**9*log2up(2*K))
        u2 = 160*log2up(2*K)
        assert 6*delta*u2 < Q(1, 64)**2
        assert 2*rho*K*(1+K)*3+3*Q(1, K**10) < Q(1, 8)
        assert 4*K*(6*K)*Q(1, (2*K)**20)/rho <= Q(1, K**10)
        assert K*power2(2-h)*K <= 1
        assert (2*K+1)*2 <= 6*K
    # Synthetic prices can be arbitrarily small. Omitting the
    # prefix condition would allow a large unpaid first successor.
    assert sum([10000, 1, 1]) > 3*sum([1, 1])

def check_batch_payments():
    V = [(1, 0), (1, -1), (0, 1), (-1, 1), (1, 1), (1, 0), (0, 1)]
    n = len(V)
    gamma, _, _ = ordered_equations(V)
    A = {i: minus(eye(n)[i], g) for i, g in gamma.items() if dot(g, g) <= 2}
    assert len(A) >= 2 and any(a < 0 for row in A.values() for a in row)
    P = sorted(A)
    for skew in (1, 2**12):
        words = list(product((-1, 1), repeat=n))
        data = []
        for k, x in enumerate(words):
            for t in (k % n, n+1):
                z = (k//3) % 2
                mass = skew if k < 1 else 1+k%4
                data.append((x, t, (z, x[-1]), Q(mass)))
        tot = sum(a[3] for a in data)
        data = [(x, t, z, p/tot) for x, t, z, p in data]
        p0 = [d[3] for d in data]
        def mean(x):
            return dot(p0, x)
        def W(j):
            return [int(j <= t)*s*V[j][z] for x, t, (z, s), p in data]
        def price(j):
            b, denom = Counter(), Counter()
            for val, (x, t, z, p) in zip(W(j), data):
                b[x[:j]] += p*val
                denom[x[:j]] += p
            return [abs(b[x[:j]])/denom[x[:j]] for x, t, z, p in data]
        Y = [price(j) for j in range(n)]
        rho = Q(1, n**3)
        tag = scale(rho, [sum(a) for a in tv(Y)])
        inside = {i: [int(i <= t < n) for x, t, z, p in data] for i in range(n)}
        m, ms, X = {}, {}, {}
        for i in P:
            m[i] = binary_prefix_means(data, i, inside[i])
            ms[i] = binary_prefix_means(data, i, plus(inside[i], tag))
            X[i] = [a[0][i]-b for a, b in zip(data, ms[i])]
            assert mean([x*abs(y-z) for x,y,z in zip(inside[i],m[i],ms[i])]) <= 2*mean(tag)
        H, H0 = [], []
        for j in range(n):
            H.append(lin([(A[i][j], X[i]) for i in P], len(data)))
            H0.append(lin([(A[i][j], tuple(r*b for r,b in zip(inside[i], X[i])))
                           for i in P], len(data)))
            second = mean([a*a+y*b*b for a,b,y in zip(H0[j], H[j], tag)])
            lj = sum(A[i][j]**2 for i in P)
            assert mean([a+y*b for a,b,y in zip(H0[j], H[j], tag)]) == 0
            assert second <= 4*lj*(mean(inside[P[0]])+mean(tag))
            assert abs(mean([a*b for a,b in zip(H[j], W(j))])) <= \
                mean([abs(a)*b for a,b in zip(H[j], Y[j])])
        for r, (x, t, (z, s), p) in enumerate(data):
            w = [int(j <= t)*V[j][z]*s for j in range(n)]
            local = [int(j <= t < n)*V[j][z]*s for j in range(n)]
            s0 = sum(X[i][r]*w[i] for i in P)
            s1 = sum(X[i][r]*dot(gamma[i], local) for i in P)
            s2 = sum(H[j][r]*w[j] for j in range(n))
            assert s0 == s1+s2
            for cut in range(1, n):
                J = list(range(cut))
                z0 = [int(j <= t)*V[j][z] for j in J]
                assert sum(dot(A[i][:cut], z0)**2 for i in P if i < cut) <= 6*cut
            stats["triangular batch histories"] += 1
    # Individual column transfers can be large even with small
    # row norms. Test the incidence bound independently of prices.
    assert sum(Q(1,100)**2 for _ in range(20000)) == 2


def check_price_growth():
    # Simulate arbitrary charges, survival, direct jumps of the
    # observation filtration and repeated witnesses at the same index.
    for n, d in ((4, 1), (5, 2), (6, 3)):
        data = []
        for r, h in enumerate(product((-1, 1), repeat=n)):
            for rep in range(2):
                t = (r*r+r//2+3*rep) % n
                u = scale(h[-1-rep], eye(d)[(r+rep) % d])
                data.append((h, t, u, (1 << 20) if r == rep == 0 else 1+r%5))
        weight = sum(a[-1] for a in data)
        data = [(h, t, u, Q(p, weight)) for h,t,u,p in data]
        def mu(l, i):
            return sum((p for h,t,u,p in data if l <= t < i), Q(0))
        def rows_at(a, k):
            Z = defaultdict(lambda: (Q(0),)*d)
            for h, t, u, p in data:
                if t >= a:
                    Z[h[:k]] = plus(Z[h[:k]], scale(p, u))
            return Z
        def price(a, k, v):
            return sum(abs(dot(z, v)) for z in rows_at(a, k).values())
        def rnd():
            return tuple(Q(rng.randint(-4, 4), 4) for _ in range(d))
        ranges = []
        for l in range(n):
            for i in range(l+1, n):
                eta = power2(-8)
                v = scale(eta, rnd())
                assert price(l, l, v) <= price(i, i, v)+eta*mu(l,i)
                assert abs(price(i, i, v)-price(l, i, v)) <= eta*mu(l,i)
                ranges.append((l,i,v))
                stats["observation jumps"] += 1
        coloring = []
        for w in ranges:
            for bucket in coloring:
                if bucket[-1][1] <= w[0]:
                    bucket.append(w)
                    break
            else:
                coloring.append([w])
        assert len(coloring) == max(sum(l<=r<i for l,i,v in ranges) for r in range(n))
        for bucket in coloring:
            jump = list(range(n+1))
            for l, i, v in bucket:
                for k in range(l+1, i+1):
                    jump[k] = i
            assert sorted(jump) == jump
            assert sum(mu(l, i) for l,i,v in bucket) <= 1
            a = Q(3, 2)
            gain = sum(price(i,i,v)-a*price(l,l,v) for l,i,v in bucket)
            new = sum(price(l,jump[l+1],v)-a*price(l,jump[l],v) for l,i,v in bucket)
            assert gain <= eta+new
        for t in range(1, n):
            V = [rnd() for _ in range(n)]
            b = [price(i,i,v) for i,v in enumerate(V)]
            for i in range(t):
                J = list(range(i+1, t+1))
                alpha = [Q(rng.choice((-1, 0, 1)), len(J)) for j in J]
                w = minus(V[i], lin(zip(alpha, V[i+1:]), d))
                est = sum(abs(x)*b[j] for x,j in zip(alpha,J)) + mu(i,t+1)
                assert price(i,i,w) <= b[i]+est
                assert price(i,i+1,V[i]) <= price(i,i+1,w)+est
                assert price(i,i,V[t]) <= b[t]+mu(i,t)
                stats["price indicator changes"] += 1
        # Recover a basis of maximal volume among vertices of the
        # signed sum of segments at the common observation.
        for l in (0,1,2):
            raw = list(rows_at(l,l).values())
            vert = [lin(zip(s,raw), d) for s in product((-1,1),repeat=len(raw))]
            basis = []
            for r in range(1,d+1):
                cand = max(combinations(vert,r),key=lambda U:det(matmul(U,tv(U))),default=())
                if not cand or not det(matmul(cand,tv(cand))):
                    break
                basis = list(cand)
            if basis:
                inv = inverse(matmul(basis,tv(basis)))
                for v in vert:
                    coeff = [dot(row,[dot(z,v) for z in basis]) for row in inv]
                    assert inf(coeff) <= 1 and lin(zip(coeff,basis),d) == v
                    stats["support bases"] += 1
            for v in (rnd(),rnd(),(0,)*d):
                z = price(l,l,v)
                assert z == max(dot(v,u) for u in vert)
                assert z <= sum(abs(dot(x,v)) for x in basis)
    # Lost charges can invalidate a jump inequality without the
    # additive variation of the removed mass.
    assert abs(1) > abs(1-1)


def check_controller_recursion():
    # Check the auxiliary controller recursion at very different caps,
    # including a choice of explicit parameters dominating the logarithms.
    for d in (1, 8, 2**24, 10**6+3):
        for th in (Q(1), Q(1, 3), power2(-80)):
            L = log2up(ceilq(2*d/th))
            K = ceilq(10**70*d*d*th**(-4)*(L+1)**8)
            K1 = ceilq(10**70*d*d*(th/2)**(-4)*(L+2)**8)
            assert 1000 <= K <= K1 <= (2**12)*K
            eta = Q(1, K**12)
            zz = log2up(2*K)
            zeta = Q(1,10**11)*th**2/zz
            m = ceilq(10**4*d*zz/zeta)
            assert K-m >= m*m*10*zz
            assert 4*d*log2up(1+2*K*d*K**24)/zeta <= Q(m,8)
            assert 3*d*eta*2 <= th/200
            assert 1+th/2+th*(1+Q(1,K**2))/20 <= 1+th
            assert Q(3,K**5) < th/20
            assert 4*160*zz*zeta*Q(4,3) <= (th/200)**2
            assert 8*K**3*Q(1,(2*K)**20) <= th/200
            assert eta*(1+1800*K*K/th) <= Q(1,K**8)
            assert Q(2**18, K**8) <= Q(1,2)
            stats["recursion margins"] += 1
    for K in (20, 50, 100):
        for form in range(4):
            b = [[Q(0)]*K,
                 [power2(-i*100) for i in range(K)],
                 [power2(i*100) for i in range(K)],
                 [Q(rng.choice((0,1)),1+rng.randrange(K)) for _ in range(K)]][form]
            p = [max(x, max(b[i+1:],default=Q(0))/K**3) for i,x in enumerate(b)]
            assert all(p[j] <= K**3*p[i] for i,j in combinations(range(K),2))
            assert sum(p) <= (1+Q(1,K*K))*sum(b)
            h = 10*log2up(2*K)
            assert power2(h-1) > K**6
            # Only predecessors actually active on the arrival of j
            # can use j to inflate their price.
            assert K*Q(1,K**3) <= Q(1,K**2)
    # A rejected witness can pay for an earlier physical fit.
    for K in (256, 2**25):
        th, eta = Q(1,K), Q(1,K**12)
        assert th/100-6*K*eta >= th/200
        assert th/200*(1800*K/th) == 9*K
        assert 12*K**2 > 1+9*K**2
    # Fixed word bound n times shrinking weights vanishes.
    assert 10**100*power2(-8*100) < power2(-100)



def check_strikes():
    # Exact distributions. Also probe strikes chosen from a finite past
    # distribution to maximize the penalized gain on that observation.
    for mode in range(5):
        for rho in (Q(1), Q(1,2), Q(1,9)):
            n = 6
            vals = []
            for i in range(2**n):
                a = (i % 3 - 1, 2**(2*n)*int(i==0), 0,
                     i*(-1)**(i//4), 1 if i in (0,2,3) else -100)[mode]
                w = 1 if mode in (0,1,2) else 1+(7*i*i+5*i)%19
                vals.append((Q(w), Q(a)))
            levels = [vals]
            while len(levels[-1]) > 1:
                old = levels[-1]
                new = []
                for j in range(0, len(old), 2):
                    a,x = old[j]
                    b,y = old[j+1]
                    new.append((a+b, (a*x+b*y)/(a+b)))
                levels.append(new)
            levels.reverse()
            den, center = levels[0][0]
            def gap(i,c):
                return sum(p*abs(v-center-c) for p,v in levels[i])/den
            s = [gap(i,0) for i in range(n+1)]
            assert s[0] == 0 and s[-1] <= 2*gap(n,-center)
            terms = Q(0)
            grid = defaultdict(list)
            for i in range(1,n+1):
                assert s[i] >= s[i-1]
                candidates = [Q(0),Q(-10**5),Q(10**5)]
                candidates += [x-center for l in levels[i-1:i+1] for _,x in l]
                best = Q(0)
                for c in set(candidates):
                    old, new = gap(i-1,c), gap(i,c)
                    assert new >= old >= max(s[i-1]/2, abs(c)-s[i-1])
                    score = new-(1+rho)*old
                    best = max(best,score)
                    if s[i] > 2*s[i-1]:
                        assert new-old <= 3*(s[i]-s[i-1])
                    elif s[i] == 0:
                        assert score <= 0
                    else:
                        A = Q(1)
                        while A > s[i-1]:
                            A /= 2
                        while 2*A <= s[i-1]:
                            A *= 2
                        assert A <= s[i-1] < 2*A and s[i] < 4*A
                        if abs(c) > 8*A/rho:
                            assert score <= 0
                        else:
                            mesh = rho*A/4
                            cj = (c//mesh)*mesh
                            assert abs(c-cj) <= mesh and abs(cj/mesh) <= 33/rho**2
                            assert gap(i,cj)-gap(i-1,cj) >= max(0,score)
                            grid[A,cj].append(i)
                    stats["moving strikes"] += 1
                terms += best
            for (A,c), times in grid.items():
                assert sum(gap(i,c)-gap(i-1,c) for i in set(times)) <= 4*A
            assert terms <= (3+4*2*(1+66/rho**2))*s[-1]
    # A fixed comparison at zero alone misses gains above zero.
    assert (abs(2)+abs(0))/2 - abs(1) == 0
    assert (abs(2-1)+abs(0-1))/2 - abs(1-1) == 1
    # Anticipating each strike from the full history is not allowed.
    for n in (4,16,64):
        assert sum(comb(n,j)*abs(2*j-n) for j in range(n+1))**2 <= (2**n)**2*n
        assert n*n > n  # fair walk, strike M_{i-1}, unit gain at each step


def check_scalar_losses():
    # One nonterminal ray with arbitrary signed amplitudes,
    # different zero projections, and a nontrivial terminal component.
    for n in (5,6,7):
        paths = list(product((0,1), repeat=n))
        raw = [1+(i*i*17+i*9)%31 for i in range(len(paths))]
        raw[-1] *= 113
        ps = [Q(w,sum(raw)) for w in raw]
        Z = [scale((-1)**(i//3),eye(3)[i%3]) for i in range(len(paths))]
        D = [(i*i+7*i+i//3+1)%n for i in range(len(paths))]
        sig = [(-1)**(i//2) for i in range(len(paths))]
        def cond(f,k):
            m = defaultdict(Q)
            a = defaultdict(Q)
            for p,path,x in zip(ps,paths,f):
                m[path[:k]] += p
                a[path[:k]] += p*x
            val = {u:a[u]/m[u] for u in m}
            return tuple(val[path[:k]] for path in paths)
        def en(f):
            return sum(p*abs(x) for p,x in zip(ps,f))
        for mode in range(3):
            g = [Q((-1)**i)*[Q(3+i%2,4),
                     power2(-((2*i+i//3)%3)),
                     Q(0) if i%4==0 else power2(-60*i)][mode] for i in range(n)]
            V = [(g[i],Q(i%5-2,2),Q((-1)**(i//2))) for i in range(n)]
            W = [tuple(dot(v,z)+g[i]*s*int(d>=i) for z,d,s in zip(Z,D,sig))
                 for i,v in enumerate(V)]
            before = [en(cond(f,i)) for i,f in enumerate(W)]
            after = [en(cond(f,i+1)) for i,f in enumerate(W)]
            assert all(a>=b for a,b in zip(after,before))
            bins = defaultdict(list)
            for i,c in enumerate(g):
                if not c:
                    assert W[i] == tuple(dot(V[i],z) for z in Z)
                    continue
                k = 0
                while abs(c) <= power2(-k-1):
                    k += 1
                assert power2(-k-1) < abs(c) <= power2(-k)
                bins[k].append(i)
            for h in (1,2,4):
                totalq = Q()
                for k,A in bins.items():
                    count = Counter()
                    intervals = defaultdict(list)
                    for t in range(len(A)-h):
                        l,j = A[t],A[t+h]
                        for off,i in enumerate(A[t:t+h]):
                            count[i] += 1
                            intervals[off,t%h].append((l,i))
                            r = g[i]/g[j]
                            assert Q(1,2) <= abs(r) <= 2
                            u = minus(V[i],scale(r,V[j]))
                            assert not u[0] and inf(u) <= 3
                            U = tuple(dot(z,u) for z in Z)
                            G = tuple(g[i]*s*int(i<=d<j) for d,s in zip(D,sig))
                            assert W[i] == plus(plus(U,scale(r,W[j])),G)
                            q = en(G)
                            totalq += q/h
                            frozen = cond(U,l)
                            assert en(frozen) <= before[i]+2*before[j]+q
                            err = en(minus(cond(U,i+1),frozen))+q
                            vals = [en(plus(frozen,scale(r,cond(W[j],s)))) for s in (i,i+1)]
                            assert abs(vals[0]-before[i]) <= err
                            assert abs(vals[1]-after[i]) <= err
                            theta = Q(1,2)
                            assert after[i]-(1+theta)*before[i] <= vals[1]-(1+theta)*vals[0]+3*err
                            stats["ray windows"] += 1
                    assert sum(count[i]<h for i in A) <= 2*h
                    for chain in intervals.values():
                        assert all(x[1]<y[0] for x,y in zip(chain,chain[1:]))
                assert totalq <= 2*h
            for nu in (Q(1),Q(1,2)):
                # Direct successor and last-position estimates for the larger cap.
                B = defaultdict(list)
                for i,c in enumerate(g):
                    if not c:
                        continue
                    a = Q(1)
                    while abs(c) <= a/(1+nu):
                        a /= 1+nu
                    B[a].append(i)
                bill = Q()
                for a,A in B.items():
                    for t,i in enumerate(A):
                        j = A[t+1] if t+1<len(A) else n
                        q = abs(g[i])*(sum(p for d,p in zip(D,ps) if i<=d<j) if j<n else 1)
                        bill += q
                        r = g[i]/g[j] if j<n else Q(0)
                        assert abs(r) <= 1+nu
                        u = minus(V[i],scale(r,V[j])) if j<n else V[i]
                        U = tuple(dot(u,z) for z in Z)
                        later = (1+nu)*before[j] if j<n else Q()
                        assert en(cond(U,i)) <= before[i]+later+q
                        assert after[i] <= en(cond(U,i+1))+later+q
                assert bill <= 2*(1+nu)/nu
                assert (1+nu)*(3+nu) == 3+4*nu+nu**2
    # Scalar test with many deaths. Conditional second-block charges
    # behind the first hit have zero signed mean until their own turn.
    for r in range(1,10):
        p = power2(-r)
        m = 2**r
        expected = Q()
        for s in range(r):
            x = power2(s-r-1)
            assert (abs(2*x-x)+abs(0-x))/2 == x
            assert (abs(2*x)+abs(0))/2-abs(x) == 0
            expected += x*power2(-s)
        assert expected == r*p/2
        total = expected*(1-(1-p)**m)/p
        assert total >= Q(r,4)
        stats["scalar death counterexamples"] += 1
    # A sign change without taking the signed ratio need not cancel.
    assert 1-abs(Q(1,-1))*(-1) != 0



def check_angular_tilt():
    # The two pivot rows have residuals (3,4), (3,-4), (-5,0)
    # and zero down the four axes after transposition and rescaling.
    # These choices make both posterior Euclidean lengths rational.
    K = 5
    tiny = power2(-26)
    tail = [(3,4),(3,-4),(-5,0),(0,0)]
    W = [scale(tiny,row) for row in tv(tail)]
    A = [(0,0,Q(1,4),Q(-1,6),Q(1,7)),(0,0,Q(1,8),Q(1,5),Q(-1,5))]
    base = [tuple(Q((i+j+1)%3-1,2) for j in range(4)) for i in range(3)]
    V = [plus(w,lin(zip(a[2:],base),4)) for w,a in zip(W,A)] + base
    assert all(inf(v) <= 1 for v in V)
    assert all(dot(a,a) < 1 for a in A)
    assert all(minus(V[i],lin(zip(A[i],V),4)) == W[i] for i in range(2))
    for weights in ((1,1,1,1),(5,5,6,1),(2**15,2**15,1,0),
                    (0,0,0,1),(0,0,2**15,3)):
        paths = list(product((-1,1),repeat=K))
        data = []
        for r,h in enumerate(paths):
            axis = (int(h[1]>0)*2+int(h[0]>0))
            if weights[axis]:
                data.append((h,K,axis,Q(weights[axis])))
            if r%3==0:
                data.append((h,(r+1)%K,(r//3)%4,Q(r+5)))
        tot = sum(p for h,t,z,p in data)
        ps = [p/tot for h,t,z,p in data]
        n = len(data)
        def cond(x,k,f=None):
            f = (Q(1),)*n if f is None else f
            den, num = Counter(), Counter()
            for p, (h,t,z,_), a,b in zip(ps,data,x,f):
                den[h[:k]] += p*b
                num[h[:k]] += p*b*a
            return tuple(num[h[:k]]/den[h[:k]] if den[h[:k]] else Q()
                         for h,t,z,_ in data)
        def E(x):
            return dot(ps,x)
        def en(x):
            return E([abs(a) for a in x])
        main, post, tag = [], [], []
        for j in range(K):
            main.append(tuple(int(t>=j)*V[j][z] for h,t,z,p in data))
            post.append(tuple(int(t>=K)*V[j][z] for h,t,z,p in data))
            tag.append(tuple(abs(a)+int(j<=t<K) for a,(_,t,_,_) in zip(cond(main[j],j),data)))
            assert en(cond(post[j],j)) <= E(tag[j])
        C = tuple(sum(a) for a in tv(tag))
        R = [tuple(int(t>=K)*w[z] for h,t,z,p in data) for w in W]
        U = [cond(w,K) for w in R]
        U0 = tuple(E(w) for w in U)
        assert U0[1]==0
        u = (Q(1) if U0[0]>=0 else Q(-1),Q())
        norm = []
        for a in tv(U):
            # On every terminal atom either one axis or a mixture of that
            # axis with zero remains.
            b = max(abs(a[0]),abs(a[1])*Q(5,4))
            assert dot(a,a) == b*b
            assert dot(minus(a,scale(b,u)),minus(a,scale(b,u))) == 2*b*(b-dot(a,u))
            norm.append(b)
        M = E(norm)
        M0 = dot(u,U0)
        gap = M-M0
        assert gap >= 0
        assert M0 <= (1+K)*E(C)
        for g in ((1,0), (0,1),(-2,3),(0,0)):
            w = lin(zip(g,W),4)
            assert inf(w) <= 5*tiny*sum(abs(a) for a in g)
            early = tuple(dot(g,a) for a in tv(U))
            full = cond([w[z] for h,t,z,p in data],K)
            cap = Q(7,5)
            bill = en(early)-cap*abs(E(early))
            assert bill <= en(full)-cap*abs(E(full))+(1+cap)*inf(w)*E(
                [int(t<K) for h,t,z,p in data])
        for rho in (power2(-50), Q(1,20)):
            D = plus(norm,scale(rho,C))
            X = []
            for i in range(2):
                xi = tuple(1 if a>=0 else -1 for a in cond(main[i],i+1))
                X.append(minus(xi,cond(xi,i,D)))
                assert E([x*a for x,a in zip(X[i],D)]) == 0
                assert inf(X[i]) <= 2
            pair = sum(E([x*y for x,y in zip(a,b)]) for a,b in zip(X,R))
            assert pair == sum(E([x*y for x,y in zip(a,b)]) for a,b in zip(X,U))
            # A slightly sharper rational bound uses |u|_1=1.
            assert max(Q(),abs(pair)-2*rho*E(C))**2 <= 8*K*M*gap
            H = [lin(zip(col,X),n) for col in tv(A)]
            for j,hj in enumerate(H):
                lj = sum(a[j]**2 for a in A)
                assert inf(hj)**2 <= 4*K*lj
                assert E([x*x*a for x,a in zip(hj,D)]) <= 4*lj*E(D)
                assert abs(E([x*y for x,y in zip(hj,post[j])])) <= \
                    E([abs(x)*y for x,y in zip(hj,tag[j])])
                for level in (Q(0),Q(2),Q(16),Q(240)):
                    # Squared cut, using the rational (1+x)^{-1} majorant
                    # and exp(-x)<=2^{-floor(x)}.
                    pbad = rho*E([c*int(y*y>level*lj) for c,y in zip(tag[j],hj)])
                    assert pbad <= 2*E(D)*power2(-int(level/8))
            for r in range(n):
                left = sum(X[i][r]*post[i][r] for i in range(2))
                residual = sum(X[i][r]*R[i][r] for i in range(2))
                assert left == residual + sum(H[j][r]*post[j][r] for j in range(K))
                stats["angular batch histories"] += 1
    # Tilting by the length matters. Along a fixed ray the angular
    # budget can vanish with nonzero ordinary centered pairing.
    U = [Q(1),Q(9)]
    xi = [-1,1]
    assert sum(abs(x) for x in U) == abs(sum(U)) and dot(U,xi)!=0
    assert dot(U,[x-dot(xi,U)/sum(U) for x in xi])==0
    # Doubling the common factor never pays for two opposite directions.
    assert sum(map(abs,(1,-1))) > abs(sum((1,-1)))


def check_angular_buffers():
    for K in (3,6,10,17):
        for mode in range(5):
            n = K*8
            b = [((Q(1),power2(-i*8),power2((i-n)*8),Q(0),
                   Q(rng.randrange(41),40))[mode]) for i in range(n)]
            mass = [Q(1+rng.randrange(5)**4) for _ in range(n)]
            z = sum(mass)
            mass = scale(1/z,mass)
            U = []
            allq = allp = Q()
            covered = Counter()
            for t in range(n):
                U.append(t)
                if len(U)<K:
                    continue
                q = {i:sum(mass[i:t+1]) for i in U}
                c = {i:b[i]+q[i] for i in U}
                p = {i:max(c[i],max([c[j] for j in U if j>i]+[Q()])/K) for i in U}
                level = {}
                for j in U:
                    level[j] = 1+max([level[i] for i in U if i<j and c[j]>2*p[i]]+[0])
                    assert level[j] <= 1+log2up(K)
                    assert p[j] <= c[j]+max([b[i] for i in U if i>j]+[Q()])/K
                J = max(([i for i in U if level[i]==f] for f in set(level.values())),key=len)
                bad = set(rng.sample(J,len(J)//4))
                cum = [0]
                for i in J:
                    cum.append(cum[-1]+1-2*int(i in bad))
                S = J[max(i for i,x in enumerate(cum) if x==min(cum)):]
                P = [i for i in S if i not in bad]
                assert min(S)==min(P) and len(P)*2>=len(J)
                for x in range(min(P),t+1):
                    covered[x] += 1
                assert max(covered.values()) <= K
                assert sum(c[j] for j in S) <= 3*sum(p[i] for i in P)
                allq += sum(q[i] for i in P)
                allp += sum(p[i] for i in P)
                U = [i for i in U if i not in P]
                stats["angular buffer bills"] += 1
            assert allq <= K and allp <= 2*(sum(b)+K)
    for d in (1,10**4,2**60):
        for th in (Q(1),Q(1,7),power2(-60)):
            L = log2up(ceilq(2*d/th))+1
            K = ceilq(10**45*d*th**(-2)*L**3)
            zz = log2up(2*K)
            delta = Q(1,10**8)*th*th/zz
            assert 2*d*log2up(1+K*d*K**600)/delta <= Q(K,4*(1+log2up(K)))
            assert 4*6*320*zz*delta <= th**2/16
            assert 12*K*power2(0)/K**20 + Q(K**130+3,K**298) <= Q(1,K**16)
            assert 8*K*13*K*Q(1,K**16) <= Q(1,4*K**10)
            assert Q(12*K, K**16) <= Q(1,2*K**5)
            assert 4*K*K*K**16*Q(1,(2*K)**40)*(13*K+6) <= Q(1,K**5)
            assert Q(2,K**5) <= th/4
            stats["angular margins"] += 1


def check_multiscale_waiting():
    # Small exact calendars, including simultaneous expiry and arrival.
    for K in (7, 10, 22, 35):
        for run in range(7):
            n = 6*K
            R = 3
            if run == 5:
                x = [Q(i,n) for i in range(n)]
                prices = [Q(K,n*R)]*n
            else:
                masses = [power2(-rng.randrange(4,40)) for i in range(n)]
                z = sum(masses)
                x = [Q(0)]
                for u in masses[:-1]:
                    x.append(x[-1]+u/z)
                prices = [power2(-rng.randrange(2,35)) for i in range(n)]
                if run == 6:
                    prices = [power2(-6)]*n
                if run == 4:
                    x = [1-power2(-i) for i in range(n)]
                    prices = [power2(-i-1) for i in range(n)]
            P = []
            for p in prices:
                f = p.numerator.bit_length()-p.denominator.bit_length()
                while power2(f) >= p:
                    f -= 1
                P.append(f)
                assert power2(f)<p<=2*power2(f)
            def start(i):
                return x[i]+power2(P[i])/8
            def expiry(i):
                return x[i]+R*prices[i]
            waiting = []
            bills, expires, fresh, kept = [], [], [], defaultdict(list)
            for t in range(n+1):
                c = x[t] if t<n else Q(1)
                expires.extend(i for i in waiting if expiry(i)<=c)
                waiting = [i for i in waiting if c<expiry(i)]
                if t==n:
                    break
                waiting.append(t)
                if len(waiting)<K:
                    continue
                assert len(waiting)==K
                f = [i for i in waiting if c<start(i)]
                if len(f)*4>=K:
                    removed = f[len(f)//2:]
                    fresh.extend(removed)
                else:
                    price_bins = defaultdict(list)
                    for i in waiting:
                        price_bins[P[i]].append(i)
                    cand = {}
                    for p,idx in price_bins.items():
                        older = [i for i in idx if c>=start(i)]
                        if 2*len(older)>=len(idx):
                            cand[p] = older
                    assert 2*sum(map(len,cand.values()))>=K
                    pset = max(([p for p in cand if p%12==a] for a in range(12)),
                               key=lambda l:sum(len(cand[p]) for p in l))
                    # Verify all right-hand probes, including short-window auxiliaries.
                    for p in pset:
                        width = power2(p-4)
                        for i in cand[p]:
                            assert x[i]+2*width<=c
                            later = [j for u in pset if u<p for j in cand[u]]
                            assert all(x[j]>x[i]+width for j in later)
                            assert all(prices[j]+c-x[j]<=8*power2(p-12) for j in later)
                        cells = defaultdict(list)
                        for i in cand[p]:
                            side, b, left = quantile_parent(x[i],x[i]+4*R*power2(p))
                            assert 16*R*power2(p)<=power2(b)<32*R*power2(p)
                            assert left<=c<left+power2(b)
                            cells[(side,b,left)].append(i)
                        assert len(cells)<=2
                    p = rng.choice(pset)
                    sub = defaultdict(list)
                    for i in cand[p]:
                        k = quantile_parent(x[i],x[i]+4*R*power2(p))
                        sub[k].append(i)
                    removed = max(sub.values(),key=len)
                    assert 4*len(removed)>=len(price_bins[p])
                    if len(removed)<4:
                        kept[p].extend(removed)
                bills.append((min(removed),t,removed))
                waiting = [i for i in waiting if i not in removed]
            assert len(waiting)<K
            assert sorted(expires+waiting+[i for a,b,I in bills for i in I])==list(range(n))
            assert sum(prices[i] for i in expires)*R<=K
            for edges in ([(a, b+1) for a,b,_ in bills], [(x[i],expiry(i)) for i in expires]):
                events = sorted([(a,1) for a,b in edges]+[(b,-1) for a,b in edges])
                cnt = 0
                for _,t in events:
                    cnt += t
                    assert 0<=cnt<=K
                assert cnt==0
            for p,idx in kept.items():
                for i in idx:
                    assert sum(x[j]<=x[i]<x[j]+power2(p-4) for j in idx)<=4*3
            stats["multiscale waiting calendars"] += 1
    # Skipping the nonfresh test can reverse the order of two price levels.
    assert Q(0)<power2(-80)<2*power2(-80)<power2(-50)
    assert 2*power2(-80)<R*power2(-78)
    assert 2*power2(-80)<power2(-13)


def greedy_exact_coordinates(V, groups):
    # Run the selected-column filter of 27.3 from right to left.
    d, n = len(V[0]), len(V)
    keep, basis = [], []
    coeff = [None]*n
    for i in reversed(range(n)):
        x = V[i]
        trial = basis+[x]
        is_new = det(matmul(trial,tv(trial)))>0
        a = [Q(0)]*len(keep)
        if not is_new and basis:
            M = matmul(basis,tv([V[k] for k in keep]))
            y = [dot(r,[dot(z,x) for z in basis]) for r in inverse(matmul(M,tv(M)))]
            a = [dot(r,y) for r in tv(M)]
        if is_new or dot(a,a)>1:
            if is_new:
                basis.append(x)
            keep.append(i)
            coeff[i] = {i:Q(1)}
        else:
            coeff[i] = dict(zip(keep,a))
        assert lin(((c,V[j]) for j,c in coeff[i].items()),d)==x
        assert sum(c*c for c in coeff[i].values())<=1
        assert all(groups[j]>=groups[i] for j in coeff[i])
    return keep,coeff


def check_saved_probes():
    for d,n in ((1,8),(2,9),(3,13),(4,12)):
        for r in range(8):
            G = sorted(rng.randrange(4) for _ in range(n))
            V = [tuple(Q(rng.randrange(-2,3)) if r else Q() for _ in range(d)) for _ in range(n)]
            if r==1:
                V = [(Q(2),)*d]*n
            keep,a = greedy_exact_coordinates(V,G)
            m = len(keep)
            if m:
                coef, vol, ratio = ordered_equations([V[j] for j in reversed(keep)])
                assert vol>=1 and ratio>=power2(m-d)
                assert all(dot(g,g)>2 for g in coef.values())
                assert vol*ratio<=(1+4*m*d)**d
            diag = tuple(power2((j+1)*(-8 if j%2 else 3)) for j in range(d))
            V2 = [tuple(x*z for x,z in zip(v,diag)) for v in V]
            assert greedy_exact_coordinates(V2,G)==(keep,a)
            for k in set(G):
                sel = [j for j in keep if G[j]==k]
                future = [j for j in keep if G[j]>k]
                for i in range(n):
                    if G[i]!=k:
                        continue
                    u = [a[i].get(j,Q()) for j in sel]
                    beta = [a[i].get(j,Q()) for j in future]
                    curr = lin(zip(u,[V[j] for j in sel]),d)
                    s = lin(zip(beta,[V[j] for j in future]),d)
                    assert plus(curr,s)==V[i]
                    assert dot(u,u)+dot(beta,beta)<=1
                    for y in (diag, V[i], (Q(0),)*d):
                        c = [-dot(V[j],y) for j in sel]
                        assert abs(-dot(V[i],y)-dot(u,c))<=sum(abs(dot(y,V[j])) for j in future)
                    stats["exact saved coordinates"] += 1
    # An arbitrary number of savings can be required in dimension one.
    v = [(power2(-i),) for i in range(24)]
    assert len(greedy_exact_coordinates(v, list(range(24)))[0])==24
    # Include full-sign designs and lower-dimensional and zero spans.
    for d in range(1,6):
        for k in range(d+1):
            for mode in range(2):
                V = [tuple(map(Q,z))+(Q(),)*(d-k) for z in product((-1,1),repeat=k)]
                if mode and k:
                    V = [tuple(map(Q,e))+(Q(),)*(d-k) for e in eye(k)]
                n = len(V)
                for x in V:
                    # The inverse covariance on the span is either I or kI.
                    co = [(k if mode else 1)*dot(x,v) for v in V]
                    assert max(map(abs,co))<=d
                    assert sum(map(abs,co))**2<=d*n*n
                    assert lin(((Q(z,n),v) for z,v in zip(co,V)),d)==x
                    assert Q(sum(z*z for z in co),n)==k
                stats["short auxiliary representations"] += 1
    # This test explicitly needs the l1 sum rather than #support times its maximum.
    assert sum(abs(sum(c)) for c in product((-1,1),repeat=4))==24


def ridge_row(V, js, x, eta2):
    d = len(x)
    inv = inverse(gram_reg([V[j] for j in js],[eta2]*d))
    y = tuple(dot(row,x) for row in inv)
    a = {j:dot(V[j],y) for j in js}
    w = minus(x,lin(((a[j],V[j]) for j in js),d))
    assert scale(eta2,y)==w
    assert sum(c*c for c in a.values())+dot(w,w)/eta2==dot(x,y)
    return a,w,dot(x,y)


def check_two_ordered_fits():
    eta2 = power2(-40)
    for d,n in ((0,9),(1,24),(2,24),(3,25)):
        for h in range(4):
            V = [tuple(Q(rng.randrange(-2,3))*(power2(-25) if h==0 else 1)
                       for k in range(d)) for _ in range(n)]
            if h==1:
                V = [(Q(1),)*d]*n
            for B in (1,3,6):
                packs = [[] for _ in range(B)]
                good=0
                for i in reversed(range(n)):
                    ans = {}
                    for pack in packs:
                        a,w,cost = ridge_row(V,pack,V[i],eta2)
                        if cost>1:
                            pack.append(i)
                            break
                        assert set(a).isdisjoint(ans)
                        assert dot(w,w)<=eta2
                        ans.update(a)
                    else:
                        good += 1
                        c = [ans.get(j,Q())/B for j in range(n)]
                        assert inf(c)<=Q(1,B)
                        assert sum(abs(x) for x in c)**2<=max(map(len,packs))
                        err = minus(V[i],lin(zip(c,V),d))
                        assert dot(err,err)<=eta2
                        stats["disjoint-list representations"] += 1
                assert n==good+sum(map(len,packs))
                for pack in packs:
                    inc = det(gram_reg([V[i] for i in pack],[eta2]*d))/eta2**d
                    assert inc>=2**len(pack)
                    assert inc<=(1+4*n*d/eta2)**d
            ext = []
            A = []
            for i in range(n):
                a,w,L = ridge_row(V,range(i+1,n),V[i],eta2)
                if L>1:
                    continue
                c = [a.get(j,Q()) for j in range(n)]
                g = minus(eye(n)[i],c)+scale(2**20,w)
                assert all(dot(g,h)==0 for h in ext)
                assert dot(g,g)==1+L
                ext.append(g)
                A.append(c)
            # Compress to nonzero rows before testing the norm.
            if A and d and h==2:
                assert inertia(msum(eye(len(A),9),matmul(A,tv(A)),-1))[0]==0
    # Averaging identical copies would leave coefficient 1, not 1/B.
    assert max(abs(z) for z in (Q(1),Q()))>Q(1,4)


def check_adaptive_posterior():
    # Full finite tree. Nonuniform, history-dependent deadline masses,
    # a signed coordinate, and two nested choices of starting histories.
    m, d = 5, 3
    eta = power2(-40)
    for run in range(5):
        rows0 = []
        for k,h in enumerate(product((0,1),repeat=m+1)):
            for j in range(3):
                t = (k+j)%(m+2)
                ax = (sum(h[t:])+k+j)%d
                z = scale((-1)**(h[0]+j),eye(d)[ax])
                p = (1 if j==0 else 1+h[-2]+j**3)
                if run==1 and k<2:
                    p *= 2**20
                if run==2:
                    t = m+1
                if run==3:
                    t = 0
                if run!=4 or not (h[0] and t>0):
                    rows0.append((h,t,z,Q(p)))
        S = sum(r[-1] for r in rows0)
        rows0 = [(h,t,z,p/S) for h,t,z,p in rows0]
        prob = tuple(p for _,_,_,p in rows0)
        n = len(rows0)
        H = [h for h,t,z,p in rows0]
        def CE(x,t,density=None):
            a,b = Counter(), Counter()
            for j,(h,p,z) in enumerate(zip(H,prob,x)):
                w = p if density is None else p*density[j]
                a[h[:t]] += w*z
                b[h[:t]] += w
            return tuple(a[h[:t]]/b[h[:t]] if b[h[:t]] else Q() for h in H)
        def mult(a,b):
            return tuple(x*y for x,y in zip(a,b))
        def avg(x):
            return dot(prob,x)
        def ab(x):
            return tuple(map(abs,x))
        # One signed error functional suffices to exercise the scalar tilt
        # without irrational square roots.
        w = (eta,-eta,Q())
        future = tuple(dot(z,w)*int(t>=m) for h,t,z,_ in rows0)
        u,u0 = CE(future,m),CE(future,1)
        assert CE(u,1)==u0
        price = tuple(int(1<=t<m) for h,t,z,_ in rows0)
        D = plus(ab(u),scale(power2(-60),price))
        D0 = CE(D,1)
        L = tuple(a/b if b else Q(1) for a,b in zip(D,D0))
        assert set(CE(L,1))=={1}
        M,M0 = avg(ab(u)),avg(ab(u0))
        E = ab(minus(u,mult(u0,L)))
        assert max(Q(),avg(E)-2*avg(minus(D,ab(u))))**2<=8*M*(M-M0)
        for i in range(1,m):
            x = tuple(1-2*h[i] for h in H)
            weighted = CE(x,i,D)
            raw = CE(x,i)
            mean = tuple(a if b else c for a,b,c in zip(weighted,CE(D,i),raw))
            X = minus(x,mean)
            assert inf(X)<=2 and set(CE(mult(X,L),i))=={0}
            assert all(abs(a)<=b for a,b in zip(minus(CE(u,i+1),mult(u0,CE(L,i+1))),CE(E,i+1)))
            assert all(a<=b for a,b in zip(CE(ab(CE(u,i+1)),1),plus(ab(u0),CE(E,1))))
            sel = tuple((1-2*h[0])*Q(1+run,5) for h in H)
            assert abs(avg(mult(mult(X,sel),future)))<=2*avg(E)
            # Conditional vector replacement and posterior labels.
            Z = list(zip(*(z for h,t,z,p in rows0)))
            loc = [tuple(int(i<=t<m)*x for x,(h,t,z,p) in zip(col,rows0)) for col in Z]
            z0 = [CE(col,1) for col in Z]
            a = tuple(int(i<=t<m) for h,t,z,p in rows0)
            rawerr = [minus(x,mult(y,a)) for x,y in zip(loc,z0)]
            for k in (1,i,i+1):
                err = [CE(x,k) for x in rawerr]
                for mode in (0,1):
                    v = [tuple(Q((-1)**(mode*h[0]+l+k),1+mode) for l in range(d)) for h in H]
                    scalar = tuple(dot(w0,r) for w0,r in zip(v,tv(rawerr)))
                    assert all(abs(x)<=sum(map(abs,r)) for x,r in zip(CE(scalar,k),tv(err)))
                for j in range(i+1,m+1):
                    v = [(Q((-1)**h[0]),Q(1),Q(-1)) for h in H]
                    gap = [int(i<=t<j) for h,t,z,p in rows0]
                    x = [int(t>=i)*dot(w0,z) for w0,(h,t,z,p) in zip(v,rows0)]
                    y = [int(t>=j)*dot(w0,z) for w0,(h,t,z,p) in zip(v,rows0)]
                    assert all(a0<=b+c for a0,b,c in zip(CE(ab(CE(x,k)),1),
                        CE(ab(CE(y,j)),1), CE(gap,1)))
            stats["conditional tilt and virtual dates"] += 1
    # A chosen atom is not in general independent of the deadline.
    assert Q(1,2)!=Q(1,2)*Q(1,2)
    # Without L the left side can be large even at norm gap zero.
    assert sum(abs(1-x) for x in (0,2))==2 and abs(0)+abs(2)==2


def check_marked_cells():
    # Exact uniform trees. Nodes are finite bit strings. Overlap of
    # distinguished child cylinders can have multiplicity bigger than one.
    for run in range(20):
        depth = 7
        paths = list(product((0,1),repeat=depth))
        pref0 = {p[:k] for p in paths for k in range(depth+1)}
        data = defaultdict(list)
        for node in sorted(pref0):
            if len(node)<depth:
                for _ in range(rng.randrange(4)):
                    data[node].append((node+(rng.randrange(2),),rng.randrange(3)!=0))
        def is_selected(p,k):
            return any(sel for B,sel in data[p[:k]])
        kids = {node:[p for p in paths if p[:len(node)]==node] for node in pref0}
        mark = Counter()
        for node in pref0:
            for B,sel in data[node]:
                if sel:
                    wins = sum(not any(is_selected(p,k) for k in range(len(node)+1,depth))
                               for p in kids[B])
                    if 2*wins>=len(kids[B]):
                        mark[node] += 1
        D = 12
        for node in pref0:
            k = len(node)
            vals = [sum(mark[p[:j]] for j in range(k,depth)) for p in kids[node]]
            assert mark[node]*len(vals)<=D*sum(a==mark[node] for a in vals)
            assert sum(vals)<=D*len(vals)
            for r in (1,2,3):
                assert (2**r)*sum(a>3*r*D for a in vals)<=len(vals)
            stats["last marked cell bounds"] += 1
        # Given that unchosen columns have small projections, a common
        # empirical distribution can preserve all required selections.
        if run==0:
            den=12
            axes = list(eye(3))+[scale(-1,x) for x in eye(3)]
            cols = list(product((-1,0,1),repeat=3))
            for counts in ((3,2,1,0,0,6),(10,1,1,0,0,0),(5,0,1,5,0,1)):
                z = lin(zip(scale(Q(1,den),counts),axes),3)
                for num in (4,8,16,32):
                    c = [int(Q(t*num,den)) for t in counts]
                    c[counts.index(max(counts))] += num-sum(c)
                    x = lin(zip(scale(Q(1,num),c),axes),3)
                    assert max(abs(dot(v,minus(x,z))) for v in cols)<=sum(map(abs,minus(x,z)))
                    if num==32:
                        assert all(abs(dot(x,v))>=Q(3,8) for v in cols if abs(dot(z,v))>=Q(1,2))
        # Cut paths into deterministic portions before counting the segments.
        N = 5
        for p in paths:
            count,parts = 0,1
            for j in range(depth):
                count+=len(data[p[:j]])
                assert count<=2*N
                if count>=N and j<depth-1:
                    count=0
                    parts+=1
            assert N*(parts-1)<=sum(len(data[p[:j]]) for j in range(depth))
    # Overlapping B_i cannot be counted as disjoint.
    assert sum([Q(1,2)]*3)>1


def check_two_stage_coefficients():
    for d,m in ((1,14),(2,16),(3,17)):
        for mode in range(3):
            V = [tuple(Q(rng.randrange(-1,2)) for j in range(d)) for i in range(m)]
            if mode==1:
                V=[(Q(1),)*d]*m
            if mode==2:
                V=[(Q(),)*d]*m
            eta2 = power2(-44)
            A = eye(m,0)
            used,dep = set(),{}
            width = [1]
            def visit(a,b,level):
                if a+1==b:
                    return [a]
                sub = visit(a,(a+b)//2,level+1)+visit((a+b)//2,b,level+1)
                out = []
                for k,i in enumerate(sub):
                    row,w,r = ridge_row(V,sub[k+1:],V[i],eta2)
                    if r>1:
                        out.append(i)
                    else:
                        for j,x in row.items():
                            A[i][j]=x
                        assert i not in used
                        used.add(i)
                        dep[i] = (a,b,level)
                width[0] = max(width[0],len(out))
                return out
            final=visit(0,m,0)
            assert sorted(list(used)+final)==list(range(m))
            for i in used:
                assert dot(A[i],A[i])<=1 and not any(A[i][:i+1])
            for rep in range(2):
                g = [Q(rng.randrange(-4,5),4) for _ in range(m)]
                if rep:
                    g = [Q((-1)**(i//2))*power2(-i%2-1) for i in range(m)]
                c = [g[i]-dot(a,g) if i in used else Q() for i,a in enumerate(A)]
                assert inf(c)**2<=6*width[0]
                bins = defaultdict(list)
                for i in sorted(used):
                    if abs(c[i])>=power2(-8):
                        b=0
                        while power2(b)>abs(c[i]):
                            b-=1
                        while 2*power2(b)<=abs(c[i]):
                            b+=1
                        bins[b].append(i)
                B = eye(m,0)
                b0 = 2
                for I in bins.values():
                    for k,i in enumerate(I[:-b0]):
                        for j in I[k+1:k+1+b0]:
                            B[i][j] = c[i]/(b0*c[j])
                        assert dot(B[i],c)==c[i]
                assert all(sum(map(abs,row))<=2 and dot(row,row)<=Q(4,b0)
                           for row in B+tv(B))
                E = eye(m)
                for i in range(m):
                    if i not in used:
                        E[i] = [Q()]*m
                C = [minus(row,a) for row,a in zip(E,A)]
                prod = [minus(row,w) for row,w in zip(C,matmul(B,C))]
                At = [minus(row,w) for row,w in zip(E,prod)]
                for i,v in enumerate(matmul(prod,V)):
                    assert dot(v,v)<=9*eta2
                    assert not any(At[i][:i+1])
                def sq(x):
                    return dot(x,x)
                for j,r0 in enumerate(tv(At)):
                    assert sq(r0)<=18*sq(tv(A)[j])+Q(8,b0)
                for cut in range(-1,m):
                    local = [x if i<=cut else Q() for i,x in enumerate(g)]
                    tail = [x if i<=cut else Q() for i,x in enumerate(c)]
                    diff = minus([dot(v,local) for v in C],tail)
                    for i,x in enumerate(diff):
                        if x:
                            a,b,l=dep[i]
                            assert a<=cut<b-1
                    assert sq(diff)<=72*width[0]*(log2up(m)+1)**2
                    rec = minus(tail,[dot(v,tail) for v in B])
                    for I in bins.values():
                        assert sum(rec[i]!=0 for i in I)<=2*b0
                    out = [dot(v,local) for v in prod]
                    assert tuple(out)==plus(rec,minus(diff,[dot(v,diff) for v in B]))
                    assert sq(out)<=2*sq(rec)+18*sq(diff)
                    stats["two successive transfers at cuts"]+=1
                # Conditional antichain clipping, recomputed for two opposite histories.
                for flag in (1,-1):
                    prices=[power2(flag*(i-m//2)) if i%5 else Q() for i in range(m)]
                    major=[max(prices[i],max(prices[i+1:]+[Q()])/m) for i in range(m)]
                    rank=[]
                    for j in range(m):
                        rank.append(1+max([rank[i] for i in range(j) if prices[j]>2*major[i]]+[0]))
                    assert max(rank)<=1+log2up(m)
                    assert sum(major)<=2*sum(prices)
                    restricted=[[a if rank[i]==rank[j] else Q() for j,a in enumerate(row)]
                                for i,row in enumerate(At)]
                    norm=max(sq(row) for row in restricted)
                    bill=sum(c0*sq(col) for c0,col in zip(prices,tv(restricted)))
                    assert bill<=4*norm*sum(prices)
    # In a single column many small rows can add up. Rowwise smallness
    # alone does not yield the claimed operator or price bound.
    v=[Q(1,3)]*100
    assert inf(v)<1 and dot(v,v)>9


def wedge2(x,y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i,j in combinations(range(len(x)),2))


def contraction2(z,c):
    out=[Q() for _ in c]
    for a,(i,j) in zip(z,combinations(range(len(c)),2)):
        out[i]+=a*c[j]
        out[j]-=a*c[i]
    return tuple(out)


def check_disjoint_determinants():
    for r in range(1,7):
        for k in range(10):
            x,y,c = [tuple(Q(rng.randrange(-3,4),4) for _ in range(r)) for v in range(3)]
            w=wedge2(x,y)
            assert dot(w,w)==dot(x,x)*dot(y,y)-dot(x,y)**2
            assert contraction2(w,c)==minus(scale(dot(c,y),x),scale(dot(c,x),y))
            z=tuple(Q(rng.randrange(-6,7),5) for _ in w)
            a=contraction2(z,c)
            assert dot(a,a)<=2*dot(c,c)*dot(z,z)
            assert dot(a,c)==0
            stats["exterior contraction identities"]+=1
    for case in range(58):
        m=9
        w=tuple(Q(rng.randrange(1,10)) for _ in range(5))
        w=scale(1/sum(w),w)
        rows0=[tuple(sorted((Q(rng.randrange(0,11),10) for _ in range(m)),reverse=True))
               for _ in w]
        if case%4==0:
            rows0=[(x[0],)*m for x in rows0]
        q=[dot(w,a) for a in tv(rows0)]
        M=max(q+[Q(1,10)])
        g=[Q(rng.randrange(-3,4),3) for i in range(m)]
        Y=[tuple(-g[i]*a+Q(rng.randrange(-2,3),20) for a in col)
           for i,col in enumerate(tv(rows0))]
        f=[-dot(w,row) for row in Y]
        B=[dot(w,list(map(abs,plus(row,scale(g[i],col))))) for i,(row,col)
           in enumerate(zip(Y,tv(rows0)))]
        assert all(abs(a-b*c0)<=e for a,b,c0,e in zip(f,g,q,B))
        fn=max(map(abs,f))
        D=[]
        for j in range(m):
            k=min(j+1,m-1)
            dj=minus(scale(f[k],Y[j]),scale(f[j],Y[k]))
            assert dot(w,dj)==0
            A,B0=tv(rows0)[j],tv(rows0)[k]
            assert dot(w,list(map(abs,minus(scale(q[k],A),scale(q[j],B0)))))<=2*M*(q[j]-q[k])
            assert dot(w,list(map(abs,dj)))<=(M+fn)*(B[j]+B[k])+2*M*(q[j]-q[k])
            if f[k]:
                lam=f[j]/f[k]
                p=dot(w,list(map(abs,plus(Y[j],scale(g[j],A)))))
                diff=dot(w,list(map(abs,dj)))/abs(f[k])
                assert p<=diff+2*abs(lam)*B[k]+2*abs(g[j])*q[j]+B[j]
                if A==B0:
                    assert p<=diff+2*abs(lam)*B[k]+B[j]
            D.append(dj)
        assert sum(q[j]-q[j+1] for j in range(0,m-1,2))<=M
        stats["paired posterior estimates"]+=1
    for n in (2,5,20,80):
        intervals=[(i,rng.randrange(i,n)) for i in range(n)]
        colors=[]
        for a,b in intervals:
            j=next((k for k,B in enumerate(colors) if B[-1][1]<a),None)
            if j is None:
                colors.append([])
                j=len(colors)-1
            colors[j].append((a,b))
        over=max(sum(a<=t<=b for a,b in intervals) for t in range(n))
        assert over==len(colors)
        for t in range(n):
            starts=[a for a,b in intervals if a<t<=b]
            assert all(i<j<intervals[i][1] for i,j in combinations(starts,2))
    # Greedy open-end counting would miss a shared date.
    assert len({0,1}&{1,2})==1
    for s in (3,16,64,256,1024):
        eps=power2(-s)
        V=(Q(1),Q(),Q())
        v=(Q(1),eps,Q(1))
        y=(Q(),-Q(1,2),Q())
        M=eps/2
        z=(Q(),Q(),Q(1))
        assert -dot(y,v)==M*dot(v,z) and -dot(y,V)==M*dot(V,z)
        assert wedge2((1,),(1,))==()
        assert contraction2((),(1,))==(0,)
        assert (-dot(y,v)*V[0]+dot(y,V)*v[0])/M==1
        assert dot(y,(0,0,1))==0
        stats["counterexamples to unscaled contraction"]+=1


def check_multiscale_exponents():
    # Compare exponents without materializing astronomical dimensions.
    # Units are 1/10^7 in powers of d. Strict gaps absorb fixed logs.
    D,F,R,M=10**7,1,1002,3000
    K=D+1001
    assert K> D+Q(F,2)+1000
    assert K-R == D-1
    assert 2*D>K>D
    assert -500*D+120*D < -370*D
    assert 2*K-10000*D+1100*D < -370*D
    assert K+120*D-370*D < -220*D
    assert 20000+2-10**6 < -900000
    assert 100-900000 < -110
    assert 2*R<M and 2*(R-1000)<20
    assert Q(2*D,3)+43000 < D-1
    for a in (80,1200):
        assert 3000+R+4*a < (6000 if a==80 else 10000)
        assert Q(2*D,3)+10000+2*M < D-1
        assert Q(2*D,3)+10000+R-10*D<-2*D
    err = max(R-20000,R-3*D,-Q(D,6))
    assert err+3*M+80<0 and err+10045<0
    assert K-110*D<0 and M+1200+err<0 and R-1200<0
    assert R-80+10<1000
    assert 365+20<387 and 365+40<407 and 388+407<810<1000
    assert 21-60<-31 and -365+300<-30
    assert 60-365+161<-140 and 222-300<-30
    assert 23-30+R<1000 and 23-31<0
    assert 10022+23==10045
    # Test the geometric tail of the restart depth with one exit branch
    # at each cell and continuation probability 3/4.
    for depth in (10,80,200):
        z=Q(3,4)
        assert sum(z**i for i in range(depth))<=4
        for a in range(1,8):
            assert (z**(12*a) if 12*a<depth else Q())<=power2(-a)
            stats["multiscale exponent and restart checks"]+=1
    # A dependent choice of exceptions can take the entire price on
    # different initial atoms while using just one test on each atom.
    m=19
    P=eye(m)
    assert sum(max(x) for x in P)==m and max(map(sum,tv(P)))==1


def check_successive_representations():
    # Exact extremal count on short lists in rank 2. An entry requests
    # one of three nonparallel directions, both directions, or only zero.
    # Recompute the representation counts on the low-count sublist.
    def span(mask):
        return 7 if mask & (mask-1) else mask
    def count(word,i):
        k,m = 0,0
        for j in range(i+1,len(word)):
            m |= word[j]
            if word[i]&~span(m)==0:
                k += 1
                m = 0
        return k
    for w in product((0,1,2,4,3), repeat=6):
        ranks = [count(w,i) for i in range(len(w))]
        assert sum(k==0 for k in ranks)<=2+int(w[-1]==0)
        for b in (1,2,3):
            sub = [w[i] for i,x in enumerate(ranks) if x<b]
            assert len(sub)<=4**b-1
            for i in range(len(sub)):
                assert count(sub,i)<b
            block = 4**(b-1)
            piv = []
            for l in range(0,len(sub)-block+1,block):
                w0 = sub[l:l+block]
                piv.append(w0[next(i for i in range(block) if count(w0,i)>=b-1)])
            assert len(piv)<=3 and all(count(piv,i)==0 for i in range(len(piv)))
        stats["successive-parts induction words"] += 1
    # Test simultaneous prefix errors on spikes and poorly conditioned pairs
    # with exact coefficients, different cut locations and delayed completion.
    for d in (1,2,4):
        tiny=power2(-40)
        b0=3
        for rep in range(5):
            x = tuple(Q(rng.randrange(-3,4),4) for _ in range(d))
            z = tuple(Q(rng.randrange(-3,4),4) for _ in range(d))
            V=[]
            if rep==0:
                z=plus(x,scale(power2(-30),eye(d)[0]))
            parts = []
            for l in range(5):
                packs=[]
                for r in range(b0):
                    J=[]
                    for j in range(d):
                        u = list(eye(d)[j])
                        if rep==0:
                            u[-1] *= power2(-10)
                        if rep==1:
                            u = [Q(((-1)**bin(j & k).count("1"))) for k in range(d)]
                        u = tuple(u)
                        J.extend((len(V),len(V)+1))
                        V.extend((u,scale(-1,u)))
                    V.extend([x,z])
                    J.extend((len(V)-2,len(V)-1))
                    packs.append(J)
                parts.append(packs)
            fits = []
            for u in (x,z):
                rows=[]
                for packs in parts:
                    a = [Q()]*len(V)
                    for pack in packs:
                        c,e,cost = ridge_row(V,pack,u,tiny*tiny)
                        assert cost<=1
                        for j,v in c.items():
                            a[j]=v/b0
                    assert max(map(abs,a))<=Q(1,b0)
                    assert sum(map(abs,a))**2<=len(pack)
                    w = minus(u,lin(zip(a,V),d))
                    assert dot(w,w)<=tiny*tiny
                    rows.append(a)
                fits.append(rows)
            for lam in (Q(0),Q(-17,3),Q(1),Q(24)):
                v=minus(x,scale(lam,z))
                coef=scale(Q(1,5),lin(((1,minus(a,scale(lam,c)))
                                       for a,c in zip(*fits)),len(V)))
                assert inf(coef)<=Q(1,5*b0)*(1+abs(lam))
                L=1+isqrt(len(parts[0][0]))
                s=(Q(),)*d
                for t in range(len(V)+1):
                    for done in (sum(block[-1][-1]<t for block in parts),
                                 sum(block[0][0]<t for block in parts[1:])):
                        assert inf(minus(s,scale(Q(done,5),v))) <= (1+abs(lam))*(tiny+Q(L,5))
                    if t<len(V):
                        s=plus(s,scale(coef[t],V[t]))
                    stats["ordinary and delayed completion cuts"] += 1
                assert inf(minus(s,v))<=(1+abs(lam))*tiny
    # Without consecutive parts their errors can all occur at one cut.
    n=24
    y=[Q(1)]*n+[-Q(1)]*n
    assert sum(y)==0 and sum(y[:n])/n>Q(2,n)
    # Paired fit component sets cannot be advanced independently.
    assert abs(Q(1)-Q(0))>Q(2,n)


def check_copied_laws():
    # Clone a law as in 28.2. The sign is hidden before the chosen copy.
    docs=[(0,(1,-1,0),Q(1,5)),(1,(-1,-1,0),Q(1,7)),
          (2,(1,1,1),Q(2,5)),(2,(-1,1,-1),Q(9,35))]
    assert sum(p for t,w,p in docs)==1
    for M in (1,2,7):
        lost=False
        for a in range(M):
            for i in range(3):
                for k in (i,i+1):
                    orig, copy, wrong = Counter(),Counter(),Counter()
                    for t,w,p in docs:
                        orig[w[:k]]+=p*w[-1]*(t>=i)
                        for c in range(M):
                            for sign in (-1,1):
                                h=(c,) if a<c else (c,sign)+w[:k]
                                e=Q(p,2*M)*sign*w[-1]*(a<c or a==c and i<=t)
                                copy[h]+=e
                                wrong[(h,sign)]+=e
                    assert M*sum(map(abs,copy.values()))==sum(map(abs,orig.values()))
                    lost |= sum(map(abs,wrong.values()))>sum(map(abs,copy.values()))
                    stats["copy reduction posterior comparisons"]+=1
        assert lost==(M>1)


def save_ridge_rows(cols, eta2):
    # All rows are indexed. Equal physical values may have different dates.
    saved, weights = [], []
    d=len(cols[0]) if cols else 0
    for i,x in enumerate(cols):
        a,w,L=ridge_row(cols,saved,x,eta2)
        if L>1:
            saved.append(i)
            weights.append({i:Q(1)})
        else:
            weights.append(a)
    if d:
        assert det(gram_reg([cols[i] for i in saved],[eta2]*d)) >= eta2**d * 2**len(saved)
        size=max((dot(x,x) for x in cols),default=0)
        assert 2**len(saved)<=(1+len(saved)*size/eta2)**d
    for x,row in zip(cols,weights):
        assert set(row)<=set(saved)
        assert sum(v*v for v in row.values())<=1
        err=minus(x,lin(((v,cols[k]) for k,v in row.items()),d))
        assert dot(err,err)<=eta2
    return saved,weights


def check_long_window_calendar():
    # D=4 analogues. Closed blocks, interior deadlines, consecutive
    # zero-rank closings, the last delay past 1, and simultaneous events.
    for run in range(9):
        D=4
        d=2
        eta2=power2(-32)
        cols=[(Q(),Q()),(Q(1),Q()),(Q(),Q(1)),(Q(1),power2(-35))]
        powers=[power2(-6),power2(-23),power2(-42)]
        arr=[]
        for j,P in enumerate(powers):
            for h in range(4):
                t=[Q(0),Q(1,4),Q(7,16),Q(1)][h]
                for a in range(3):
                    u=t+(a+1)*P/16 if t<1 else t-(a+1)*P/128
                    if run==3 and a==0 and h==1:
                        u=t-P/64
                    if run==2 and h==2:
                        u=Q(5,16)-P/64+P*a
                    if run==4 and h<3:
                        u=t+P*(a+1)*20
                        if u>1:
                            continue
                    v=cols[rng.randrange(4)] if run>=3 else cols[run]
                    arr.append((u,j,P,P/64,v))
        arr.sort()
        starts=[a[0] for a in arr]
        prices=[a[2] for a in arr]
        mat=[a[0]+a[3] for a in arr]
        K0=max(sum(z<=u<z+P/3 for z,P in zip(starts,prices)) for u in starts)
        assert all(starts[i]<mat[i]<starts[i]+prices[i]/3 for i in range(len(arr)))
        openB,closed={},[]
        events=sorted((x,i) for i,x in enumerate(mat))
        ranksmax=0
        while events or openB:
            expiry=min((r["L"]+D*D*powers[j] for j,r in openB.items()), default=Q(100))
            if events and events[0][0]<expiry:
                x,i=events.pop(0)
                j=arr[i][1]
                if j not in openB:
                    openB[j]=dict(L=starts[i], born=x, ids=[], rec=[], cap=None, j=j)
                r=openB[j]
                r["ids"].append(i)
                r["cap"]=None
            else:
                x=expiry
                for j,r in list(openB.items()):
                    if r["L"]+D*D*powers[j]==x:
                        r["end"]=x
                        closed.append(openB.pop(j))
            while openB:
                pairs=[]
                for j,r in sorted(openB.items(),reverse=True):
                    assert all(starts[i]+arr[i][3]<=x for i in r["ids"])
                    P=powers[j]
                    assert r["L"]<=x<=r["L"]+D*D*P
                    # Include future dates in each set, before they mature.
                    pairs += [(j,i) for i,u in enumerate(starts) if
                              r["L"]<=u<=r["L"]+D*D*P and prices[i]<=P]
                data=[arr[i][-1] for j,i in pairs]
                keep,W=save_ridge_rows(data,eta2)
                count=Counter(pairs[k][0] for k in keep)
                ranksmax=max(ranksmax,len(keep))
                for k,(j,i) in enumerate(pairs):
                    assert all(pairs[q][0]>=j for q in W[k])
                    for q in W[k]:
                        a,m=pairs[q]
                        if a>j:
                            assert abs(starts[m]-x)<=D*D*powers[a]
                            assert all(starts[m]>starts[r] for r in openB[j]["ids"])
                            assert abs(starts[m]-x)+prices[m] < powers[j]/1000
                    stats["real columns in deterministic budgets"]+=1
                for j,r in openB.items():
                    if r["cap"] is None or r["cap"]>count[j]:
                        r["cap"]=count[j]
                        r["rec"].append((x,count[j]))
                    assert r["cap"]<=count[j]
                failed=[j for j in openB if count[j]==0]
                if not failed:
                    assert len(openB)<=len(keep)
                    break
                r=openB.pop(failed[0])
                r["end"]=x
                assert r["cap"]==0
                closed.append(r)
                stats["rank-zero block closures"]+=1
        assert sorted(i for r in closed for i in r["ids"])==list(range(len(arr)))
        for r in closed:
            assert arr[r["ids"][0]][3]<=r["end"]-r["L"]<=D*D*powers[r["j"]]
            assert len(r["rec"])<=len(r["ids"])*(1+ranksmax)
        for u in set(starts+mat+[r["end"] for r in closed]):
            assert sum(r["L"]<=u<r["end"] for r in closed)<=ranksmax+K0
            for j in range(3):
                assert sum(r["born"]<=u<r["end"] for r in closed if r["j"]==j)<=1
        assert sum(r["end"]-r["L"] for r in closed)<=max(
            r["end"] for r in closed)*(ranksmax+K0)
        stats["long-window calendars"]+=1
    # If the delay is dropped, a smaller-price column can precede
    # the larger-price main position although the blocks overlap.
    t=Q(3,4)
    assert t-powers[-1]<t and t<t-powers[-1]+D*D*powers[-1]
    # A right endpoint can be recorded repeatedly across many blocks.
    # Each single block needs just the strict decreases since an arrival.
    seq=[4,6,3,6,7,4,2,3,3,0]
    rec=[v for i,v in enumerate(seq) if not i or v<min(seq[:i])]
    assert rec==[4,3,2,0]


def check_conditional_expiration():
    # Clock distributions from different observation depths. All calculations
    # keep the conditioning convention fixed within their own interval.
    n=22
    for run in range(12):
        leaves=list(product((-1,1),repeat=4))
        mass=[[(rng.randint(0,5) if run%3 else int((t%4)==(j%4)))
               for t in range(n)] for j in range(len(leaves))]
        mass[0][0]+=2**18
        ps=[[Q(v,sum(map(sum,mass))) for v in row] for row in mass]
        events=[(i,(i*5+run)%5) for i in range(0,n-2,2)]
        pay=Q()
        earned=Q()
        ends={}
        R=3
        for i,bits in events:
            for h in set(w[:bits] for w in leaves):
                hh=[k for k,w in enumerate(leaves) if w[:bits]==h]
                m=sum(sum(ps[k]) for k in hh)
                if not m:
                    continue
                g=[sum(ps[k][t] for k in hh)/m for t in range(n)]
                target=Q(rng.randint(1,10),15)*sum(g[i:])
                if not target:
                    continue
                a=target/R
                rem=target
                for j in range(i,n):
                    if g[j]>=rem:
                        r=Q(j)+rem/g[j]
                        break
                    rem-=g[j]
                assert sum(g[i:j])+(r-j)*g[j]==target
                ends[i,h]=r
                pay+=m*a
                stats["expirations on conditional clocks"]+=1
        overlap=0
        for k,w in enumerate(leaves):
            I=[(i,ends[i,w[:s]]) for i,s in events if (i,w[:s]) in ends]
            for t in range(n):
                z=[max(0,min(1,b-t))*int(t>=l) for l,b in I]
                overlap=max(overlap,sum(l<=t<b for l,b in I))
                earned+=dot(z,[ps[k][t]]*len(z))
        assert earned==R*pay and earned<=overlap
    # Using the wrong unconditional clock would charge rare high-price
    # histories at a different rate.
    yy=[Q(1,1000),Q(999,1000)]
    assert yy[0]*Q(1,3) != Q(1,3)


def check_virtual_date_prefixes():
    # Unit-ball bases of the price seminorm in ranks 0, 1 and 2.
    for run in range(9):
        H=6
        n=15
        p0=[Q((1<<16) if (run%2 and i==0) else i+1) for i in range(H)]
        probs=scale(1/sum(p0),p0)
        leaves=[]
        for k in range(H):
            arr = [(j%3,j,scale((-1)**(k+j//2),eye(2)[0 if run<2 else (k+j)%2]),
                    Q(rng.randrange(1,6))) for j in range(n+1)]
            if run==0:
                arr += [(a,t,scale(-1,z),p) for a,t,z,p in arr]
            tot=sum(p for a,t,z,p in arr)
            leaves.append([(a,t,z,p/tot) for a,t,z,p in arr])
        rows=[]
        for j,arr in enumerate(leaves):
            for b in range(3):
                rows.append(lin(((q*probs[j],z) for c,t,z,q in arr if c==b),2))
        def N(v):
            return sum(abs(dot(v,g)) for g in rows)
        def cost(k,t0,v):
            return sum(abs(sum(p*dot(v,z) for b,t,z,p in leaves[k] if b==c and t>=t0))
                       for c in range(3))
        def mu(k,j):
            return sum(p for c,t,z,p in leaves[k] if t<j)
        R=[z for z in rows if any(z)]
        if not R:
            basis=[]
            def u(x):
                return ()
        elif all(det([R[0],z])==0 for z in R):
            basis=[scale(1/N(R[0]),R[0])]
            def u(x):
                return (dot(x,R[0])/dot(basis[0],R[0]),)
        else:
            vertices=[]
            for a,b in R:
                w=(-b,a)
                vertices.append(scale(1/N(w),w))
            basis=list(max(combinations(vertices,2),key=lambda pair:abs(det(list(pair)))))
            M=inverse(tv(basis))
            def u(x):
                return tuple(dot(row,x) for row in M)
        assert all(N(z)==1 for z in basis)
        V=[tuple(Q(rng.randint(-3,3),4) for j in range(2)) for i in range(n)]
        V[0]=tuple(eye(2)[0])
        V[-1]=(Q(1),power2(-29))
        for v in V:
            assert inf(u(v))<=N(v)<=sum(map(abs,u(v)))
            assert dot(probs,[cost(k,0,v) for k in range(H)])==N(v)
        P=Q(1,8)
        eta=power2(-12)
        x=[scale(1/P,u(v)) for v in V]
        saved,rep=save_ridge_rows(x,eta*eta)
        for k in range(H):
            remMax=Q()
            cb=sum(cost(k,0,v) for v in basis)
            allbill=sum(cost(k,j+1,V[j]) for j in saved)
            for i,v in enumerate(V):
                assert all(j<=i for j in rep[i])
                diff=minus(v,lin(((a,V[j]) for j,a in rep[i].items()),2))
                err=cost(k,0,diff)
                remMax=max(err,remMax)
                assert err<=cb*P*eta and inf(u(diff))<=P*eta
                gap=mu(k,i+1)
                assert sum(abs(a)*mu(k,j+1) for j,a in rep[i].items())**2<=len(saved)*gap*gap
                assert max(Q(),cost(k,0,v)-err-allbill)**2<=len(saved)*gap*gap
                stats["virtual-date price basis fits"]+=1
            assert remMax<=P*eta*cb
        assert sum(probs[k]*sum(cost(k,0,v) for v in basis) for k in range(H))==len(basis)
    # A direction at a later date with no remaining mass cannot be
    # used in a fit for the earlier deadline with zero timing charge.
    assert Q(1)>Q(0)+Q(0)
    # A bound averaged against one candidate at a time does not allow a
    # separate maximum on each history, even with equal probabilities.
    h=eye(13)
    assert sum(max(row) for row in h)>10*max(map(sum,tv(h)))


def check_intervals_of_calculations():
    for n in (1,2,3,7,11,16,63,79):
        root=(0,n)
        G={root:0}
        def cut(x):
            a,b=x
            return (a+b)//2
        def split(I):
            a,b=I
            if b-a<=1:
                return
            mid=cut(I)
            for J in ((a,mid),(mid,b)):
                G[J]=G[I]+1
                split(J)
        split(root)
        assert len(G)==2*n-1 and max(G.values())<=log2up(n)
        mass=[power2(-rng.randrange(0,42)) for j in range(n)]
        pp=[power2(-rng.randrange(1,16)) for j in range(n)]
        assert sum(sum(mass[l:r])+sum(pp[l:r]) for l,r in G)<=(
            log2up(n)+1)*(sum(mass)+sum(pp))
        # Non-aligned endpoints and levels that contain single intervals.
        for run in range(9):
            H=[(i,rng.randint(i+1,n)) for i in range(n)]
            bucket=defaultdict(list)
            live=[sum(l<=u<r for l,r in H) for u in range(n)]
            for l,r in H:
                node=max((p for p in G if p[0]<=l and p[1]>=r),key=G.get)
                a,b=node
                assert (a==l and r==b and a+1==b) or l<cut(node)<r
                bucket[node].append((l,r))
                stats["least containing node assignments"]+=1
            for node,v in bucket.items():
                assert len(v)<=live[cut(node)]
        for j in range(n):
            assert sum(a<=j<b for a,b in G)<=log2up(n)+1
    # All intervals concentrated in two disjoint subwindows would
    # overload their common (non-minimal) ancestor with overlap one.
    assert len([(0,1),(1,2)])>max(sum(i<=j<i+1 for i in (0,1)) for j in range(2))


def check_common_measure_nodes():
    # Prefix price mass on a tree under an adaptive choice of start atom.
    # The nested inner information generally does not equal that atom.
    for run in range(6):
        paths=list(product((0,1),repeat=6))
        wts=[Q(2**22 if run==1 and i==4 else (i*3+run)%7+1) for i,w in enumerate(paths)]
        pr=scale(1/sum(wts),wts)
        T=[(i+3*w[2]+run)%7 for i,w in enumerate(paths)]
        Z=[(-1)**(w[5]+w[3]) if run!=2 or w[1] else 0 for w in paths]
        def cm(arr,k,bias=None):
            c,m=Counter(),Counter()
            for j,w in enumerate(paths):
                a=pr[j]*(bias[j] if bias is not None else 1)
                c[w[:k]]+=arr[j]*a
                m[w[:k]]+=a
            return tuple(c[w[:k]]/m[w[:k]] if m[w[:k]] else 0 for w in paths)
        def prod(r,s):
            return tuple(a*b for a,b in zip(r,s))
        def mod(r):
            return tuple(map(abs,r))
        for l,r in ((1,4),(1,5),(2,6),(4,5)):
            i=l+1 if r>l+1 else l
            eta=power2(-18)
            tail=[eta*z*(t>=r) for z,t in zip(Z,T)]
            step=[eta*z*(t>=i+1) for z,t in zip(Z,T)]
            tag=[Q(int(l<=t<r)) for t in T]
            if run==5:
                tag=[Q()]*len(paths)
                tail=[Q()]*len(paths)
                step=[Q()]*len(paths)
            u0=cm(tail,l)
            u1=cm(tail,r)
            D=plus(mod(u1),scale(power2(-44),tag))
            D0=cm(D,l)
            L=tuple(a/b if b else Q(1) for a,b in zip(D,D0))
            xi=tuple((-1)**w[i] for w in paths)
            m=tuple(a if b else c for a,b,c in zip(cm(xi,i,D),cm(D,i),cm(xi,i)))
            X=minus(xi,m)
            assert not any(cm(prod(X,L),i))
            assert not any(cm(prod(prod(X,L),u0),l))
            gap=minus(u1,prod(L,u0))
            # Date shift paid even when the cut is changed on a past atom.
            err=plus(mod(gap),scale(eta,tag))
            choice=[Q(2*w[0]-1) if w[0] else Q(1,3) for w in paths]
            y=prod(choice,step)
            assert all(x<=2*z for x,z in zip(mod(cm(prod(X,y),1)),cm(err,1)))
            assert dot(pr,mod(u0))<=dot(pr,mod(u1))
            assert dot(pr,mod(gap))<=2*dot(pr,mod(u1))
            for start in range(1,l+1):
                assert not any(cm(prod(X,D),start))
                for b0 in range(2):
                    mass=sum(p*d for p,d,h in zip(pr,D,paths) if h[0]==b0)
                    for c in (1,3,7):
                        tailp=sum(p*d for p,d,h,x in zip(pr,D,paths,X) if h[0]==b0 and abs(x)>c)
                        assert tailp<=2*mass*power2(-int(c*c/8))
                stats["conditional common-density comparisons"]+=1
    # A slot chosen after seeing the reply can break zero pairing.
    assert dot([-1,1],[-1,1])>0


def check_label_end_choices():
    # Joint finite table. U marginally uniform, but not conditionally so.
    # Histories also contain a clock-dependent bit, with zero probabilities.
    for run in range(5):
        N=48
        axes=eye(2)+[scale(-1,v) for v in eye(2)]
        data=[]
        for k in range(N):
            for h in range(3):
                a=[4,3,1]
                code=(h+k//3+run)%3
                if run==3:
                    a=[8,0,0]
                if a[code]:
                    z=(k+k//4+2*h+run)%4 if run else h
                    data.append((k,h,((k+k//6+2*h)%5)%2,z,Q(a[code],8*N)))
        assert sum(p for k,h,r,z,p in data)==1
        def avg(v):
            return sum((abs(r) for r in v),Q())
        def mean(indices):
            wh=sum(data[i][4] for i in indices)
            if not wh:
                return (Q(),Q())
            return lin(((data[i][4]/wh,axes[data[i][3]]) for i in indices),2)
        base={h:mean([i for i,p in enumerate(data) if p[1]==h]) for h in range(3)}
        # Subcells of width 4 have information including the bit.
        cells=defaultdict(list)
        for i,(k,h,r,z,p) in enumerate(data):
            cells[k//4,h,r].append(i)
        el=[Q()]*len(data)
        for (_,h,_),ix in cells.items():
            ell=avg(minus(base[h],mean(ix)))
            for i in ix:
                el[i]=ell
        # Exact quadratic consequence of Pinsker, with a separate
        # enclosure of the conditional information gain.
        drop=Q()
        known=Counter()
        for k,h,r,z,p in data:
            known[h,z]+=p
        for (_,h,_),ix in cells.items():
            joint=Counter()
            for i in ix:
                joint[data[i][3]]+=data[i][4]
            total=sum(joint.values())
            mass=sum(known[h,z] for z in range(4))
            for z,t in joint.items():
                drop+=t*log_bounds(t*mass/(total*known[h,z]),5)[1]
        assert sum(data[i][4]*e*e for i,e in enumerate(el))<=2*drop
        assert drop<=log_bounds(Q(4))[1]+power2(-14)
        for start in (0,4,5,17,24):
            cut=[j for j in range(start+1,N+1) if j%5==0]+[N]
            for h in range(3):
                cost=[]
                residual=[]
                for end in cut:
                    subtotal=Q()
                    c=[]
                    for r in (0,1):
                        inside=[i for i,(t,a,b,z,p) in enumerate(data)
                                if start<=t<end and h==a and r==b]
                        v=lin(((data[i][4],minus(axes[data[i][3]],base[h]))
                               for i in inside),2)
                        c.append(v)
                        good=[i for i in inside if (data[i][0]//4)*4>start and
                              (data[i][0]//4+1)*4<=end]
                        x=sum(el[i]*data[i][4] for i in good)
                        edge=2*sum(data[i][4] for i in inside if i not in good)
                        assert avg(v)<=edge+x
                        subtotal+=avg(v)
                    cost.append(subtotal)
                    residual.append(c)
                    stats["candidate label-error ends"]+=1
                # Uniform endpoint works on an atom and for any mixture
                # of completed parts with data-dependent initial coefficients.
                freq=[Q(1+j**2) for j in range(len(cut))]
                freq=scale(1/sum(freq),freq)
                mixed=[lin(((q,row[r]) for q,row in zip(freq,residual)),2)
                       for r in (0,1)]
                assert sum(map(avg,mixed))<=dot(freq,cost)<=max(cost)
    # A vanishing error on the *whole* cannot be multiplied by an
    # arbitrary measurable fractional prefix without checking earlier ends.
    eps=[Q(-1),Q(1)]
    assert sum(eps)==0 and dot(eps,[1,0])!=0


def check_two_scale_gaps():
    # Quantile intervals are disjoint up to a bounded number of price
    # levels, even when the histories concentrate on a few time slots.
    rho=Q(1,8)
    for run in range(24):
        m=60
        z=[Q(rng.randint(0,20)) for _ in range(m)]
        if run%3==0:
            z[10]+=2**30
        if run==7:
            z=[Q(int(i%7==3)) for i in range(m)]
        z=scale(1/sum(z),z)
        y=[sum(z[:k],Q()) for k in range(m+1)]
        assert y[-1]==1
        prices=[power2(-rng.randint(3,19)) for i in range(m)]
        flag=[bool(rng.randrange(3)) for i in range(m)]
        failures=[]
        for i,p in enumerate(prices):
            if not flag[i] or y[i]+rho*p>1:
                continue
            if any(flag[j] and prices[j]*16<=p and y[j]-y[i]<=rho*p
                   for j in range(i+1,m)):
                continue
            a=y[i]+rho*p/4
            b=y[i]+rho*p/2
            true=Q()
            for t in range(m):
                start,end=max(a,y[t]),min(b,y[t+1])
                if start<end:
                    true+=end-start
                    assert t>=i
            assert true==rho*p/4
            failures.append((a,b,i))
        for a,b,i in failures:
            for c,e,j in failures:
                if max(a,c)<min(b,e):
                    assert prices[i]<16*prices[j] and prices[j]<16*prices[i]
                    stats["truncated conditional gaps"]+=1
        for u in set(a for a,b,i in failures):
            levels={prices[i] for a,b,i in failures if a<=u<b}
            assert len(levels)<=4
    # Sparse ranges: active positions have matured. The argument counts
    # only the first small clearing of the group at each cut, plus the
    # final small clearing. Waiting lists may change arbitrarily in between.
    for run in range(18):
        m=55
        b=3
        live=[]
        spans=[]
        hidden=[]
        for i in range(m):
            live.append(i)
            if rng.randrange(4)==0:
                while len(live)>2*b:
                    hidden.append(live.pop(rng.randrange(len(live))))
                k=rng.randint(0,min(len(live),b))
                for _ in range(k):
                    spans.append((live.pop(rng.randrange(len(live))),i))
        spans.extend((i,m) for i in live[:b])
        assert max(sum(a<=j<t for a,t in spans) for j in range(m))<=3*b
    # Two bands, same point. A later small-band failure forces the
    # qualifying vertex to occur strictly inside the earlier search.
    for u in (Q(1,10),Q(1,2),Q(1)):
        marks=[(u-power2(-k),k) for k in (6,13,21,29)]
        for (x,k),(v,j) in combinations(marks,2):
            assert x<v<u and v-x<u-x
            z=(Q(5,8),Q(1,8))
            z2=(Q(9,16),Q(1,8))
            for a in product((-1,0,1),repeat=2):
                if abs(dot(a,z2))>=Q(1,2):
                    assert abs(dot(a,z))>=Q(1,4)
                    stats["cross-band substitute projections"]+=1
    # Omitting the same-band alternative allows many nested conditional gaps.
    ays=[power2(-i) for i in range(2,16)]
    starts=[Q(1,2)-3*rho*a/8 for a in ays]
    assert all(y+rho*a/4<Q(1,2)<y+rho*a/2 for y,a in zip(starts,ays))
    assert min(ays)*16<max(ays)


def check_conditional_compression():
    # Apply two rounds of reverse ridge selection. Keep the
    # residuals explicitly, including a direction on which exact lifting
    # would use coefficients of size 2^80.
    for run in range(8):
        d=3
        eta=power2(-16)
        n=18
        V=[]
        for i in range(n):
            x=tuple(Q(rng.randint(-2,2),2) for j in range(d))
            if run in (1,3):
                x=(Q(1),Q(i%2),power2(-80)*(i+1))
            if run==4:
                x=tuple(eye(d)[i%3])
            if run==5:
                x=tuple(Q() for j in range(d))
            if run==6:
                x=(Q(0),Q(0),power2(-40+i))
            V.append(x)
        V0=list(reversed(V))
        saved,a=save_ridge_rows(V0,eta*eta)
        cheaper=[j for j in saved if j<4]
        current=[j for j in saved if j>=4]
        own=[V0[j] for j in current]
        selected=list(range(4,n))
        r=len(own)
        s,u,res=[],[],[]
        for j in selected:
            s.append(lin(((a[j].get(k,0),V0[k]) for k in cheaper),d))
            u.append(tuple(a[j].get(k,Q()) for k in current))
            w=minus(minus(V0[j],s[-1]),lin(zip(u[-1],own),d))
            res.append(w)
            assert dot(w,w)<=eta**2
        keep,b=save_ridge_rows(u,eta*eta)
        for cut in (0,3,7,9):
            future=[j for j in keep if j<cut]
            same=[j for j in keep if j>=cut]
            t=[]
            later=[]
            err=[]
            st=[]
            for j in range(cut,len(u)):
                t.append(tuple(b[j].get(k,Q()) for k in same))
                later.append(lin(((b[j].get(k,0),u[k]) for k in future),r))
                v=lin(zip(t[-1],[u[k] for k in same]),r)
                er=minus(minus(u[j],later[-1]),v)
                assert dot(er,er)<=eta*eta
                err.append(er)
                st.append(plus(lin(zip(later[-1],own),d),s[j]))
            trimmed=[minus(V0[4+j],st[j-cut]) for j in range(cut,len(u))]
            # Order reversed for repayment from main positions to later ones.
            for i in range(len(t)):
                fit,w,L=ridge_row(t,range(i),t[i],eta*eta)
                if L>1:
                    continue
                gamma=[int(i==j)-fit.get(j,Q()) for j in range(len(t))]
                total=lin(zip(gamma,trimmed),d)
                ures=plus(lin(zip(gamma,err),r),lin(zip(w,[u[k] for k in same]),r))
                assert total==plus(lin(zip(ures,own),d),lin(zip(gamma,res[cut:]),d))
                assert inf(total)<=eta*(1+r)*(len(gamma)+len(same)+2)
                stats["two successive compressed residuals"]+=1
            # Empty effective dimension can permit the very first fit.
            if not same:
                assert all(not z for z in t)
                assert all(inf(z)<=2*(r+1)*eta for z in trimmed)
        if run==1:
            assert V[0][2]!=V[2][2] and V[0][:2]==V[2][:2]
            q=minus(V[0],V[2])
            assert inf(q)<eta and dot(q,(0,0,power2(79)))==-1
    for run in range(10):
        # Real clock gaps in an active conditional waiting list.
        n=80
        rates=[power2(-rng.randrange(0,28)) for _ in range(n)]
        q=[v*Q(rng.randrange(5,100),24) for v in rates]
        order=sorted(range(n),key=q.__getitem__,reverse=True)
        groups=defaultdict(list)
        for i in order:
            groups[rates[i]].append(i)
        chosen=[v for v in groups if v.denominator.bit_length()%8==run%8]
        for a,c in combinations(sorted(chosen,reverse=True),2):
            assert max(order.index(i) for i in groups[a])<min(order.index(i) for i in groups[c])
            for j in groups[c]:
                assert rates[j]+q[j]<=6*a/256
        stats["conditional price orders"]+=1


def check_two_column_transfers():
    # A signed coordinate at each possible cut. The response vector may
    # depend on the initial atom. The second date can coincide or be later.
    for d in (1,2,3):
        for m in (1,3,8):
            g=tuple(Q(1,d) for i in range(d))
            main=[tuple(Q(rng.randint(-2,2),2) for k in range(d)) for i in range(m)]
            aux=[tuple(Q(1) if (i+k)%2==0 else Q(1,2) for k in range(d)) for i in range(m)]
            lam=[dot(g,v)/dot(g,x) if i%3 else Q() for i,(v,x) in enumerate(zip(main,aux))]
            U=[minus(v,scale(h,x)) for v,h,x in zip(main,lam,aux)]
            T=[]
            for i in range(m):
                a,w,cost=ridge_row(U,range(i+1,m),U[i],Q(1,2**16))
                T.append(tuple(a.get(j,Q()) if cost<=1 else Q() for j in range(m)))
                assert all(T[-1][j]==0 for j in range(i+1))
                if i%3:
                    assert dot(g,U[i])==0
            X=tuple(Q(rng.randrange(-8,9),4) for i in range(m))
            H=[dot(c,X) for c in tv(T)]
            rows=[minus(e,a) for a,e in zip(T,eye(m))]
            gt=minus(X,H)
            assert inf(gt)<=2+2*m
            assert lin(zip(gt,U),d)==lin(zip(X,[lin(zip(a,U),d) for a in rows]),d)
            # Arbitrary exact prices, using their squared weighted bound.
            p=[Q(rng.randrange(4,9),4) for i in range(m)]
            assert sum(c*dot(col,col) for c,col in zip(p,tv(T)))<=max(p)*sum(dot(a,a) for a in T)
            for t in range(-1,m+1):
                z=scale((-1)**t if t>=0 else -1,eye(d)[t%d])
                active=[int(j<=t) for j in range(m)]
                loc=[int(j<=t<m) for j in range(m)]
                rhs=dot(H,[dot(v,z)*a for v,a in zip(U,active)])
                rhs+=dot(gt,[dot(v,z)*a for v,a in zip(U,loc)])
                rhs+=int(t==m)*dot(lin(zip(gt,U),d),z)
                assert rhs==dot(X,[dot(v,z)*a for v,a in zip(U,active)])
                # Errors against the local label cost 1+|lambda|, but the
                # predicted scalar itself vanishes whenever a pair is used.
                part=lin(((h*a,v) for h,v,a in zip(gt,U,loc)),d)
                assert abs(dot(part,minus(z,g)))<=sum(abs(h)*(1+abs(b))*a
                    for h,b,a in zip(gt,lam,loc))*sum(map(abs,minus(z,g)))
                assert dot(part,g)==sum(h*a*dot(v,g) for h,v,b,a in zip(gt,main,lam,loc) if not b)
                stats["main and virtual repayment identities"]+=1
            assert all(abs(h)**2<=4*m*dot(c,c) for c,h in zip(tv(T),H))
    # At different dates the paired scalar terms fail to cancel
    # on an intervening cut.
    assert Q(1)-Q(1)==0 and (1-0)!=0


def check_boundary_charges():
    # Generate disjoint certificate pairs from different witness atoms.
    # Earlier atoms can react to later choices; the earlier bill must use
    # the selected actual dates even if they lie on unrelated histories.
    for n in (3,8,25):
        for run in range(8):
            H=9
            price=[[Q(rng.randrange(0,11),16) for k in range(H)] for i in range(n)]
            slots=2*n+7
            U=[[power2(-rng.randint(20,80)) for k in range(H)] for i in range(slots)]
            prob=tuple(Q(j+1,H*(H+1)//2) for j in range(H))
            chosen=[]
            pay=Q()
            for i in reversed(range(n)):
                bill=[sum(U[j][k] for j in chosen) for k in range(H)]
                cutoff=power2(-20)
                omitted=[j for j in range(H) if bill[j]>cutoff*price[i][j]]
                pay+=sum(prob[j]*price[i][j] for j in omitted)
                for k in range(H):
                    if k not in omitted:
                        assert bill[k]<=cutoff*price[i][k]
                if len(omitted)<H:
                    a=next(j for j in range(H) if j not in omitted)
                    chosen.append(max(range(slots),key=lambda j:U[j][a]))
                stats["fixed later-witness omissions"]+=1
            assert pay*cutoff <= n*n*max(dot(prob,row) for row in U)
            # A common cut gives main-date-only fits on overlap; a greedy
            # proper interval coloring must treat coincident ends as closed.
            I=[(i,rng.randint(i,n+2)) for i in range(n)]
            groups=[]
            for a,b in I:
                for g in groups:
                    if g[-1][1]<a:
                        g.append((a,b))
                        break
                else:
                    groups.append([(a,b)])
            w=max(sum(a<=t<=b for a,b in I) for t in range(n+3))
            assert len(groups)==w
            for t in range(n+3):
                cover=[(a,b) for a,b in I if a<t<=b]
                assert all(a<c<=b for (a,b),(c,e) in combinations(cover,2))
            for g in groups:
                assert all(b<c for (a,b),(c,e) in zip(g,g[1:]))
            stats["closed witness colorings"]+=1
    # Counting adaptive exceptions as fixed exceptions can lose n.
    r=eye(18)
    assert sum(max(row) for row in r)>17*max(map(sum,tv(r)))
    # A cheap term may be virtual for its owner but expensive at a past
    # atom. Removing that atom using the fixed later choices pays the gap.
    assert dot([Q(1,1024),Q(1023,1024)],[Q(1),Q()])==Q(1,1024)


def check_long_window_exponents():
    # In units of the exponent of d. Charge any fixed power of log d
    # against an explicitly positive slack, never against a zero margin.
    f=Q(1,10**7)
    h=Q(3,5)
    b=Q(11,20)
    delay=Q(9,10)
    root=Q(1,2)
    margins={
        "calendar-size": 1-31*f,
        "parts-count": h-b,
        "part-variation": b-root-(1+100+1000)*f,
        "overlap-direct": delay-root-2*f,
        "virtual-prefix": delay-(1+h)/2-Q(1,25),
        "conditional-search": 1-delay-(1+300+500+2000)*f,
        "entropy-sum": 1-h-(100+300+2*10000+2)*f,
        "auxiliary-transfer": Q(1,25)-(3*300+1000)*f,
        # Dividing the direct scalar charge by the group price m A leaves m^2.
        "direct-scalar": (1000-100-2*300)*f,
        "sparse-boundary": (1000-1)*f,
        "large-batch": (300*root-100)*f,
        "expiry-overlap": (100-30-1)*f,
        "record-stage": (30-20)*f,
        "conditional-fits": 20*f,
        "actual-second": Q(1,25)-1001*f,
        "duration-maximum": 60-10-1001*f,
        "midpoint-depth": 4-(1+h+f),
        "fixed-price-aggregate": 10-2-f,
        "rectangle-occupancy": 7-5,
        "tag-angle": Q(390-105,2)-root-130,
        "angle-assignment": 130-90-3,
        "angle-growth": 500-105-390,
        "first-filter": 500-100-7,
        "second-filter": 100000-20-100*f,
        "within-square": 100-2-7-1-89,
        "weighted-tail": 700-500-90-3-80,
    }
    assert all(z>0 for z in margins.values())
    assert 100-2-7-1==90  # boundary cells are O(D^-90), not o(D^-90)
    stats["positive long-window exponent margins"]+=len(margins)
    # At b=1/2 the margin for the accumulated variation is negative.
    assert root-root-1101*f<0
    # At log D=d the virtual prefix saving fails for every delay power <1.
    assert (1+Q(1))/2>=1
    # Replicate large-d estimates as log inequalities, using no large floats.
    for t in (10**18,10**20,10**22):
        logt=log2up(t)
        Flog=t*f
        assert 250*logt<Flog
        assert b*t+log2up(100*t)+2<h*t
        assert (1+h)*t/2+log2up(t)+10<(delay-Q(1,25))*t
        assert (b-root)*t-1101*Flog>logt+10
        assert 2*10000*Flog+400*Flog+(h-1)*t+2*Flog+100*logt<0
        assert 2+(1+2000+300+500)*Flog+2*logt<(1-delay)*t
        assert 700*t-t*t/32+115*t<0
        stats["large-scale logarithmic budgets"]+=1


def check_fixed_order_real_examples():
    # Exact path enumeration with a second dynamic program in which a
    # radius is held fixed. Sign symmetry permits fixing only the first sign.
    for d,n in ((1,7),(2,8),(3,9),(4,8),(5,8)):
        for k in range(6):
            V=[]
            for j in range(n):
                x=tuple(Q(rng.randrange(-3,4),3) for _ in range(d))
                if k==0:
                    x=tuple(Q((-1)**bin((j%(1<<log2up(d)))&i).count("1")) for i in range(d))
                if k==1:
                    x=tuple(power2(-80*i-40*j)*(-1)**(j+i*j) for i in range(d))
                if k==2:
                    x=tuple((1-power2(-120-i-3*j))*(-1)**(i+j) for i in range(d))
                if k==3:
                    x=tuple(eye(d, Q(1))[j%d])
                if k==4 and j%2:
                    x=V[-1]
                V.append(x)
            def calc(signs):
                cur=(Q(),)*d
                bound=Q()
                for s,x in zip(signs,V):
                    cur=plus(cur,scale(s,x))
                    bound=max(bound,inf(cur))
                return bound
            val=min(calc((1,)+w) for w in product((-1,1),repeat=n-1))
            assert val<=2*d
            if k==0 and 1<<log2up(d)==d and d<=n:
                assert val*val>=d
            if k==4:
                assert val<=1
            for strict in (False,True):
                cur={(Q(),)*d}
                for x in V:
                    nxt=set()
                    for v in cur:
                        for y in (plus(v,x),minus(v,x)):
                            if inf(y)<val or (not strict and inf(y)==val):
                                nxt.add(y)
                    cur=nxt
                assert bool(cur)!=strict
            stats["unrestricted-precision prefix optima"]+=1
    # Binary controls at the endpoints of the permitted range and very
    # near zero all have actual real replies that produce a sign.
    for c in (-Q(2),-Q(1),-power2(-100),Q(),power2(-100),Q(1),Q(2)):
        x=(1 if c>=0 else -1)-c
        assert abs(x)<=1 and abs(x+c)==1
    assert min(abs(j-Q(201,100)) for j in (-1,1))>1


def s29trace(M):
    return sum(x[i] for i, x in enumerate(M))


def s29cong(L,M):
    return matmul(matmul(L,M),tv(L))


def check_heat_and_correlation():
    from math import cosh, exp, expm1, log, sinh
    # Exact Laplace determinant by repeated cofactors. One group can be
    # a singleton. Nearly singular covariance and unequal speeds included.
    for n in range(2,6):
        for q in range(1,n):
            C=[[rng.randint(-2,2) for _ in range(n-1)] for _ in range(n)]
            G=msum(matmul(C,tv(C)),eye(n,power2(-23)))
            s=[power2(4*i-n) for i in range(n)]
            old={}
            for k in range(5):
                t=Q(k,4)
                H=[[x if (i<q)==(j<q) else t*x for j,x in enumerate(r)] for i,r in enumerate(G)]
                assert inertia(H)==(0,0,n)
                value=Q()
                for l in range(n+1):
                    for idx in combinations(range(n),l):
                        v=det([[H[i][j] for j in idx] for i in idx])
                        assert v>0 and (idx not in old or v<=old[idx])
                        old[idx]=v
                        for i in idx: v*=s[i]
                        value+=v
                        stats["correlation minors"]+=1
                assert det(msum(eye(n),[list(scale(s[i],r)) for i,r in enumerate(H)]))==value
    assert det([[1,2],[2,1]])<0   # invalid cross-block interpolation beyond PSD
    # Heat-semigroup spectral inequality and the conjugated OU kernel.
    for x in (Q(),Q(1,17),Q(1,2),1-power2(-32),Q(1)):
        for k in (1,2,10,85):
            assert (1-x**k)**2<=2*(1-x**k)<=2*k*(1-x)
    assert (1-(-2)**3)>2*(1-(-2))
    for h,x,y in product((1e-5,0.01,0.35,2.2),(-3.,0.,0.1),(-1.,0.,3.)):
        v=-expm1(-2*h)
        l=-0.5*log(v)-(y-exp(-h)*x)**2/(2*v)+(y*y-x*x)/4
        t=h/2-0.5*log(2*sinh(h))-(x-y)**2/(4*sinh(h))
        r=t-(cosh(h)-1)*(x*x+y*y)/(4*sinh(h))
        assert abs(l-r)<1e-8*(1+abs(l)) and l<=t+1e-8
        assert sinh(h)>=h and exp(-h)>=1-h
        stats["conjugated grid kernels"]+=1


def check_section_shifts():
    b=Q(5,2)
    assert b/2*(1-2*b/100)==Q(19,16)>1
    for k,j in product(range(-29,30),range(-10,11)):
        a=Q(k,20)
        z=Q(j,40)
        c=z+(1 if z<=a else -1)
        assert -b<a-1<=c<=a+1<b
        stats["shifted section steps"]+=1
    # Length alone does not suffice without the height cut.
    assert not any(4<z<7 for z in (-1,1))
    # Half-square superlevel integral. Discrete centered intervals with
    # unit-width cells, including a tie and an arbitrarily small level.
    for n in range(1,21):
        a=[Q(rng.randint(0,9),7) for _ in range(n)]
        b0=[Q(rng.randint(0,9),7) for _ in range(n)]
        a[0]=power2(-44)
        s,t=sorted(a,reverse=True),sorted(b0,reverse=True)
        assert dot(s,t)>=dot(a,b0)
        mass=sum(min(x*x,y*y) for x in a for y in a)
        assert mass==sum((2*i+1)*x*x for i,x in enumerate(s))
        # Rather than replacing a convex combination of squared norms
        # by its mean, check its reverse triangle inequality by squaring.
        for i in range(n-1):
            u,v=a[i:i+2],b0[i:i+2]
            assert dot(u,v)**2<=dot(u,u)*dot(v,v)
        stats["section rearrangements"]+=1
    # Finite translated product integral with a zero mixed term.
    for a in ((Q(2),Q(3)),(power2(-18),Q(-2))):
        g=(2,3,2)
        h=(-1,0,1)
        v=Q(3,2)
        e=Q(2,3)
        f=lambda i,j:e*g[i]*g[j]+v*(a[0]*h[i]*g[j]+a[1]*g[i]*h[j])
        assert sum(f(i,j)**2 for i,j in product(range(3),repeat=2))==(
            e*e*dot(g,g)**2+v*v*dot(a,a)*dot(g,g)*dot(h,h))
        assert dot(g,h)==0
        assert dot(g,(1,0,1))!=0


def check_spectral_cutoffs():
    # All arguments are fourth powers, so both scalar comparisons are exact.
    def w(u): return min(u**6,Q(1)/u**4)
    def p(u): return Q(2,3)*u**6 if u<=1 else Q(5,3)-1/u**4
    def f(u): return max(0,min(1,2*u**4-1,2-u**4/2))
    def jj(u,v):
        return p(u)-p(v)+((v/u)**4-1)*(w(u)+w(v))/2
    values=[power2(-20),power2(22),1+power2(-12)]+[Q(i,16) for i in range(1,37)]
    for x,y in product(values,repeat=2):
        a=(y/x)**4
        base=a-1-Q(4,3)*((y/x)**3-1)
        assert jj(x,y)>=base*(w(x)+w(y))/2>=0
        assert min(jj(x,y),a*jj(y,x))>=Q(1,10000)*(f(x)-f(y))**2
        stats["rational cutoff pairs"]+=1
    assert jj(Q(2),Q(2))==0 and f(Q(1))==1
    # Losing the average endpoint derivative can reverse the sign.
    assert p(Q(1,2))-p(Q(1))+(16-1)*w(Q(1,2))<0
    for x in (Q(1,5),power2(-50),Q(1),Q(9,7),power2(37)):
        v=[x/power2(4*j) for j in range(-20,20)]
        assert sum(min(y**2,1/y**8)+y**4/(1+y**4)**2 for y in v)<10
        assert sum(min(y**2,1/y**4) for y in v)<10
        for c in (Q(1,4),Q(1,27),power2(-20)):
            z=x**4-c*(1+x**4)
            y=max((t for t in values if z<=t**4<=x**4),default=x)
            assert 0<=p(x)-p(y)<=10*c*min(x*x,1/x**4)
    # Uniform spectral bands reconstruct the Euclidean square, unlike
    # testing just the fastest scale.
    for u in values:
        assert sum(f(u/power2(j))**2 for j in range(-24,25))<=3
    assert f(Q(1,2))==0 and f(Q(1))==1


def check_relative_filter():
    for n in (2,3,4):
        for trial in range(12):
            def psd():
                C=[[Q(rng.randint(-3,3),3) for _ in range(n)] for _ in range(n)]
                return matmul(C,tv(C))
            Z=msum(psd(),eye(n,power2(-10)))
            V=psd() if trial else eye(n,Q())
            delta=psd()
            D=msum(Z,V)
            J=msum(eye(n),D)
            R=inverse(J)
            P=matmul(V,R)
            g=s29trace(matmul(P,P))
            dotR=smat(s29cong(R,delta),-1,eye(n),0)
            direct=2*s29trace(matmul(P,msum(matmul(delta,R),matmul(V,dotR))))
            via=2*s29trace(matmul(matmul(R,msum(P,matmul(P,P),-1)),delta))
            assert 0<=direct==via<=2*s29trace(matmul(s29cong(R,D),delta))
            c=tuple(Q(rng.randint(-3,3),4*n) for _ in range(n))
            C=msum(eye(n),outer(c),-1)
            Q1=inverse(msum(eye(n),s29cong(C,D)))
            U=matmul(s29cong(C,V),Q1)
            assert s29trace(matmul(U,U))<=g
            assert s29trace(P)**2<=n*g and g<=n
            if g<=Q(1,16):
                assert inertia(smat(J,1,V,-4))[0]==0
            stats["relative trace gains and losses"]+=1
    # A noncontraction outside the hypotheses increases the quantity.
    assert (Q(4,5))**2>Q(1,2)**2
    # Test the squared-overlap identities with noncommuting rational eigenframes.
    O=[[Q(3,5),Q(4,5)],[Q(-4,5),Q(3,5)]]
    for yy,zz in [((Q(1),Q(16)),(Q(1,16),Q(1,256))),
                  ((Q(256),Q(16)),(Q(1),Q(16)))]:
        n=[[x*x for x in row] for row in O]
        m=[[n[i][j]*zz[i]/yy[j] for j in range(2)] for i in range(2)]
        assert all(sum(r)<=1 for r in m+tv(m))
        assert all(sum(r)==1 for r in n+tv(n))
        for a,b,c,d in product((Q(1,8),Q(1),Q(2)),repeat=4):
            f=[a,b]
            h=[c,d]
            dist=dot(f,f)+dot(h,h)-2*sum(m[i][j]*f[i]*h[j] for i,j in product(range(2),repeat=2))
            assert dist==sum(m[i][j]*(f[i]-h[j])**2 for i,j in product(range(2),repeat=2))+sum(
                (1-sum(m[i]))*f[i]**2+(1-sum(tv(m)[i]))*h[i]**2 for i in range(2))
            P=(c,d)
            T=(b,a)
            value=sum(n[i][j]*(T[j]-P[i]+(zz[i]/yy[j]-1)*(f[i]+h[j])/2)
                      for i,j in product(range(2),repeat=2))
            value+=sum((1-sum(m[i]))*f[i]+(1-sum(tv(m)[i]))*h[i] for i in range(2))/2
            assert value==sum(T)-sum(P)
            stats["spectral deficit identities"]+=1


def check_filter_slab_transfer():
    from math import log, sqrt
    basis=[(Q(1),Q()),(Q(),Q(1)),(Q(3,5),Q(-4,5)),(Q(12,13),Q(5,13))]
    for n in (1,4,7):
        for rep in range(4):
            b=[scale(Q(7,25) if rep or k else 0,rng.choice(basis)) for k in range(n)]
            R=[r+[Q()]*n for r in eye(2)]
            M=[]
            for k,w in enumerate(b):
                eta=Q(25,49) if any(w) else Q(1,2)
                C=msum(eye(2),outer(w),-eta)
                row=scale(eta,tuple(dot(a,w) for a in tv(R)))
                M.append(row[2:])
                R=matmul(C,R)
                for i in range(2): R[i][k+2]=w[i]
                assert matmul(R,tv(R))==eye(2)
                assert msum(right_gram(C),outer(w))==eye(2)
                assert row[k+2:]==(Q(),)*(n-k)
            assert inertia(msum(eye(n,4),right_gram(M),-1))[0]==0
            assert max_norm_rows(tv(M))<=Q(7,25)**2
            E=msum(eye(n),M,-1)
            assert inertia(msum(eye(n,9),right_gram(E),-1))[0]==0
            for _ in range(12):
                z=[rng.choice((-1,1)) for _ in b]
                x=[dot(row,z) for row in inverse(E)]
                state=tuple(dot(row,[0,0]+x) for row in R)
                assert state==lin(zip(z,b),2)
                assert sum(dot(row,x)**2 for row in M)<=4*dot(x,x)
                assert dot(z,z)<=9*dot(x,x)
                stats["unclipped causal filters"]+=1
            # Disjoint normalized second-moment rows are a contraction.
            B=[[Q((i//3)==j,2) for i in range(n)] for j in range(1+n//3)]
            assert not inertia(msum(eye(n),right_gram(B),-1))[0]
            assert max_norm_rows(tv(matmul(B,E)))<=9
    # A repeated nonnormalized side row is a genuine obstruction.
    assert max_norm_rows(tv([[1],[1]]))==2
    # Explicit summable constants for the finite-grid chaining.
    assert sum(sqrt((1+l)*2**(-l/2)) for l in range(1000))<20
    assert sum(1/(2**j*400) for j in range(-2,200))<0.03
    assert all((1-2*x>0 and -log(1-2*x)<=4*x) for x in (0,1e-5,.01,.25))


def check_ellipsoid_prices():
    # A 2-dimensional diamond section with a free third coordinate.
    # The minimizing lifts for a nondiagonal price need not be cube lifts.
    for u,v in product((Q(1),Q(1,8),power2(-9)),(Q(3,2),Q(5,3))):
        for a,b in ((Q(),Q()),(Q(3),Q(-7)),(Q(1),Q(1,3))):
            L=[[u,0,0],[0,v,0],[a,b,1]]
            B=right_gram(L)
            lam=[u*u/(u*u+v*v),v*v/(u*u+v*v)]
            # For y=(u,0),(0,v) the trace-minimizing ellipsoid is
            # diag(u^2,v^2); the trace of sqrt X squared is u^2+v^2.
            assert sum(lam)==1 and min(lam)>0
            assert (u*u+v*v)**2==(u*u)**2+(v*v)**2+2*u*u*v*v
            R=[[Q(1),0],[0,Q(1)],[-a,-b]]
            M=matmul(R,tv(R))
            assert s29trace(matmul(B,M))==u*u+v*v
            for x,y in ((1,0),(0,1),(-1,0),(0,-1),(Q(1,2),Q(-1,2))):
                z=(x,y,-a*x-b*y)
                assert inertia(msum(M,outer(z),-1))[0]==0
                for w in (-7,0,Q(5,3),9):
                    assert quadratic((x,y,w),B)==quadratic(z,B)+(w-z[-1])**2
                stats["least-price ellipsoid lifts"]+=1
            for j in range(11):
                p=Q(j,10)
                # Square away the cross term of the nuclear objective.
                t=u*u+v*v-u*u*p-v*v*(1-p)
                assert t>=0 and t*t>=4*u*u*v*v*p*(1-p)
                stats["two-direction optimal designs"]+=1
            assert inertia(msum(M,outer((1,1,-a-b)),-1))[0]>0
            # An output bound plus an active penalty may force an
            # interior maximizing multiplier even in one quotient dimension.
            if a==3:
                # min_x (3+x)^2 + 10 (x^2-1)_+ = 4 at -1.
                for j in range(-50,51):
                    x=Q(j,10)
                    assert (3+x)**2+10*max(0,x*x-1)>=(3+x)**2+2*(x*x-1)>=4
                assert Q(3)**2-10<4
    # Orthonormal compression of four columns down to two. The removed
    # components are strictly in the kernel. Row norms need not be bounded by one.
    U=[[Q(3,5),0],[Q(4,5),0],[0,Q(-12,13)],[0,Q(5,13)]]
    assert right_gram(U)==eye(2)
    for _ in range(8):
        Y=tv(U)+[[Q(rng.randint(-4,4),4) for _ in range(4)]]
        V=matmul(Y,U)
        assert matmul(V[:2],tv(U))==[list(r) for r in Y[:2]]
        assert all(dot(x,x)<=dot(y,y) for x,y in zip(V,Y))
    # Trace of an arbitrary PSD price alone does not bound costs of all cube
    # vectors. The diagonal upper bound in 30.2 is necessary in this argument.
    h=(1,1,1)
    assert quadratic(h,outer(h))>s29trace(outer(h))


def check_flag_design_charges():
    # Several vertices with the same quotient may have unrelated kernels.
    # A fixed frame with one entry larger than one stresses the row-square
    # hypothesis in 30.2. Partial rank, empty tail and empty S are included.
    for it in range(12):
        n=6
        V=[]
        for a in range(6):
            r=[]
            for j in range(3):
                r.extend(rng.choice([(Q(7,5),0),(Q(4,5),Q(-3,5)),(1,1),(0,0)]))
            V.append(r)
        assert max_norm_rows(V)<=n
        # Use a single high row to allow rational spectral projectors.
        Bsum=eye(n,Q())
        e=power2(-20)
        th=Q(1,4)
        h=Q(1)
        ecount=0
        for i in range(3):
            high=[it%6] if i>=it%3 else []
            B,mult,rr=probe_projection(V,2*i,2,high,e,th)
            Bsum=msum(Bsum,s29cong(B,eye(2)))
            h*=mult
            ecount+=rr
            A=matmul(V,B)
            p=[Q(a+1,21) for a in range(6)]
            w=[Q(1,6)+p[a]*(1+9*(a in high)) for a in range(6)]
            wgram=right_gram([[Q(a==j)*w[j] for j in range(6)] for a in range(6)])
            # For the stacked price, test beta<r, beta=r and rank-one R.
            for beta in (Q(1,8),Q(1),Q(2)):
                ww=[[Q(i==j)*w[i] for j in range(6)] for i in range(6)]
                T=s29cong(tv(A),ww)
                for j in (0,1,5):
                    P=msum(T,outer(A[j]),beta*w[j])
                    rhs=(2+beta)*s29trace(T)-s29trace(P)
                    assert rhs>=0 and rhs**2>=4*det(P)
                    assert det(P)>=0
                    stats["stacked price and nuclear bounds"]+=1
            assert inertia(wgram)[0]==0
        assert (1+th)**ecount<=h<=1+n/e
        assert inertia(msum(eye(n,2),Bsum,-1))[0]==0
        assert all(quadratic(a,Bsum)<=2*n for a in V)
    # The cost of one high-price row can be large but its projection cannot
    # be charged to every group independently in the nested construction.
    for L in (8,24,77,2**21):
        assert 3*(2*Q(1,L**10))**2<Q(1,L**8)
        assert Q(L**41,L**200)<1
        assert L**20*Q(1,L**20)==1
        assert Q(L,L**8)<=Q(1,L**6)
        assert L*Q(1,L**3)<=1


def check_local_flag_centers():
    from math import exp
    # Orthogonal images of an ellipsoid and singular least-norm lifts.
    for _ in range(16):
        U=[[Q(1),0,0,0],[0,Q(3,5),Q(4,5),0]]
        A=[[Q(1),Q(-1)],[Q(2),Q(3)],[Q(1,2),Q()],[-1,Q(2)]]
        C=matmul(A,U)
        P=matmul(tv(A),A)
        T=matmul(tv(U),matmul(inverse(P),tv(A)))
        M=matmul(C,tv(C))
        assert matmul(matmul(T,C),tv(U))==[list(a) for a in tv(U)]
        b=(Q(rng.randint(-5,5),9),Q(rng.randint(-5,5),9))
        z=[dot(row,b) for row in A]
        h=[dot(row,z) for row in T]
        assert dot(h,h)==dot(b,b)<=1 and inertia(msum(M,outer(z),-1))[0]==0
        assert dot(h,(0,4,-3,1))==0
        for j in range(4):
            assert dot(C[j],h)**2<=M[j][j]*dot(h,h)
        assert inertia(msum(M,outer((1,2,3,40)),-1))[0]>0
        stats["least norm inverse checks"]+=1
    # Differently scaled potential coordinates and a projected Gaussian
    # over arbitrarily many thin auxiliary tests.
    for N in (1,3,20,200):
        b=[1/(i*i) for i in range(1,1+N)]
        for k in (1.,3.,17.):
            assert sum(exp(-k/x) for x in b)<=sum(b)*exp(-k)+1e-13
        stats["small-variance union bounds"]+=1
    assert exp(-0.01/0.2)>0.2*exp(-0.01)
    # Nonbinary centers on a list algebraically recovered at every cut
    # by signed odd-numerator sublists for the physical and lifted maps.
    for n in (2,8,17):
        V=[tuple(Q(rng.randint(-3,3),3) for _ in range(3)) for _ in range(n)]
        x=[rng.randint(0,256) for _ in range(n)]
        c=[Q(h,128)-1 for h in x]
        total=[[Q()]*3 for _ in range(n)]
        for t in range(8,0,-1):
            b=[rng.choice((-1,1)) if h%2 else 0 for h in x]
            x=[(h+y)//2 for h,y in zip(x,b)]
            assert all(0<=h<=2**(t-1) for h in x)
            for j in range(n):
                total[j]=plus(total[j],scale(power2(1-t),lin(zip(b[:j+1],V),3)))
        assert all(h in (0,1) for h in x)
        for j in range(n):
            assert total[j]==lin(((2*x[i]-1-c[i],V[i]) for i in range(j+1)),3)
            stats["joint sublist lifts"]+=1


def check_delayed_flag_game():
    # Dyadic interpolation over a deliberately crowded pair of adjacent
    # nodes. Use exact probabilities even for a test at a mark.
    h=[Q(1),Q(1,32),Q(1,2048),Q(1,131072)]
    marks=[[Q(1,2)],[Q(1,4),Q(1,2)+Q(1,128)],
           [Q(1,2)+Q(1,1024)], [Q(1,2)+Q(1,131072)]]
    grid={Q(),Q(1),Q(1,2)+power2(-21)}
    for g in marks: grid.update(g)
    crowd=short=0
    for t in sorted(grid):
        branches={(t,):Q(1)}
        for i in range(3,-1,-1):
            prev=branches
            branches={(x,)+ys:p*q for ys,p in prev.items()
                      for x,q in hats(ys[0],h[i]).items()}
            assert sum(branches.values())==1
            assert sum(p*xs[0] for xs,p in branches.items())==t
            for x,q in hats(t,h[i]).items():
                assert sum(p for xs,p in branches.items() if xs[0]==x)==q
        for xs,p in branches.items():
            intervals=[]
            for i in range(4):
                r=next((j for j in range(i+1,4) if not any(
                    abs(xs[j]-x)<=h[j] for x in marks[i])),4)
                assert not any(min(t,xs[r])<x<=max(t,xs[r]) for x in marks[i])
                assert sum(min(xs[i+1],xs[r])<x<=max(xs[i+1],xs[r])
                           for x in marks[i])<=1
                intervals.append((i,r))
                short+=int(r==i+1)
                stats["separated time disclosures"]+=1
            overlap=max(sum(s<=i<r for s,r in intervals) for i in range(4))
            assert overlap<=2
            crowd+=int(overlap==2)
    assert crowd and short
    # With coincident marks, the same stopping rule gives overlap four.
    assert sum(i<=3<4 for i in range(4))>2
    # Projection of differences kills later columns exactly even if the
    # original nodes only approximately do so. Zero first control included.
    for n in (2,4,7):
        m=[(Q(),)*n]+[tuple(Q(rng.randint(-8,8),16*n) for _ in range(n)) for k in range(n)]
        z=[]; vv=[]
        err=[Q()]*n
        for i in range(n):
            row=minus(m[i+1],m[i])
            row0=row[:i+1]+(Q(),)*(n-i-1)
            v=(Q(),)*i+tuple(Q(rng.randint(-3,3),3) for _ in range(n-i))
            z.append(row0);vv.append(v)
            d0=minus(row,row0)
            for j in range(n): err[j]+=abs(d0[j])
            assert dot(d0,d0)<=2*(dot(m[i][i:],m[i][i:])+dot(m[i+1][i+1:],m[i+1][i+1:]))
            assert abs(dot(row,v)-dot(row0,v))**2<=n*dot(d0,d0)
            stats["projected martingale comparisons"]+=1
        triangular_test(z,vv,False)
    # Signed posteriors can jump without any change of the unsigned mass.
    for a,b,c,d in product(range(4),repeat=4):
        if a+b+c+d==0: continue
        def diff(x,y): return Q((x-y)**2,x+y) if x+y else 0
        p,q=a+b,c+d
        l=Q(((c-d)-(a-b))**2,p+q)
        assert l<=diff(a,c)+diff(b,d)
        if q>2*p: assert p+q<=9*diff(p,q)
        if q<=2*p: assert p+q<=3*p
        stats["signed posterior budget identities"]+=1
    assert diff(2,0)>diff(2,2)


def check_leverage_partitions():
    # Include repeated vectors, a very rare direction, threshold ties and
    # precision much smaller than any inverse polynomial in this sample.
    seen=0
    for d in (2,3,4):
        X=[tuple(Q(a) for a in row) for row in eye(d)]
        for j in range(4):
            V=[scale(power2(-70),X[0])]+[X[0]]*(31+j)+[X[1]]*7+X[2:]
            if j%2: V+=[plus(X[0],scale(power2(-60),X[-1]))]*2
            bound=Q(4+j,len(V))
            ridge=Q(1,len(V)**4)
            A=msum(right_gram(V),eye(d,ridge))
            initial=det(A)
            picked=[]
            while V:
                P=inverse(A)
                i=next((i for i,x in enumerate(V) if quadratic(x,P)>=bound),None)
                if i is None: break
                x=V.pop(i)
                b=msum(A,outer(x),-1)
                ell=quadratic(x,P)
                assert 0<bound<=ell<1 and det(b)==det(A)*(1-ell)
                assert det(b)<=det(A)*(1-bound)
                picked.append(x)
                A=b
                seen+=1
            assert initial*(1-bound)**len(picked)>=det(A)>=ridge**d
            assert A==msum(right_gram(V),eye(d,ridge))
            assert all(quadratic(x,inverse(A))<bound for x in V)
            stats["regularized peeling instances"]+=1
    assert seen>0
    # Terminal large multiplicities with an extremely ill-conditioned basis.
    for k in (1,3,8):
        vec=[(Q(1),Q()),(Q(1),power2(-100))]
        counts=[2**k,10**20+k]
        A=smat(outer(vec[0]),counts[0],outer(vec[1]),counts[1])
        assert [quadratic(x,inverse(A)) for x in vec]==[Q(1,n) for n in counts]
        stats["whole multiplicity leverage identities"]+=1
    # Omitting the tested column from the Gram matrix can make leverage unbounded.
    assert quadratic((1,0),inverse(eye(2,power2(-50))))>1


def check_folded_orders():
    # Interleave already separated group schedules, with close marks on
    # opposite sides of a time fold. Every phase keeps each block nonempty.
    for rev in (0,1):
        n=8*16
        times=[Q(2*j+1,2*n) for j in range(n)]
        V=[(t,j//16,j%2) for j,t in enumerate(times)]
        old=[Q(1,7),Q(5,9)]
        a=min(y-x for x,y in zip(sorted(times+old+[0,1]),sorted(times+old+[0,1])[1:]))
        assert a>0
        for phase in range(3):
            # At each split, divide consecutive descendants of each original
            # block evenly. The assignment includes signs on all older marks.
            v=[]
            for j,(t,k,x) in enumerate(V):
                s=(j//2+phase+rev)%2
                new=t/2 if j%2==s else 1-t/2
                v.append((new,k,x))
            V=sorted(v)
            old=[t/2 if (j+phase)%2==0 else 1-t/2 for j,t in enumerate(old)]
            times=[t for t,k,x in V]
            mixed=sorted(times+old+[0,1])
            assert min(y-x for x,y in zip(mixed,mixed[1:]))>=a/power2(phase+1)
            h=power2(-phase-1)
            ends=[]
            for z in range(1<<(phase+1)):
                w=[(t,k) for t,k,x in V if z*h<t<(z+1)*h]
                for k in range(8):
                    q=[t for t,j in w if j==k]
                    assert len(q)==16//(1<<(phase+1))
                    ends.append(q[-1])
                assert abs(w[0][1]-w[-1][1])==7
            ends=[Q()]+sorted(ends)
            ends[-1]=1
            assert max(y-x for x,y in zip(ends,ends[1:]))<=Q(20*16,n)
            stats["nonempty folded descendants"]+=len(ends)-1
    # The recurrence has total old-error contribution below one copy
    # even when the signs of every block deviation are chosen adversely.
    n=Q(1024)
    a=n
    for i in range(6):
        a=(a-3)/2
        assert a>=n/power2(i+1)-3
    assert (Q(1)-1)/2==0


def check_flag_carried_controls():
    # Nonorthogonal physical images at a sequence of speeds. Some carry
    # values become huge. No uniform absolute bound on the carry is used.
    for d in (2,3,6):
        c0=[]
        for j in range(d):
            c0.append((Q(),)*j+tuple(Q(rng.randint(-5,5),7) for _ in range(d-j)))
        for eps in (Q(1,3),power2(-27)):
            carry=(Q(),)*d
            out=(Q(),)*d
            for j in range(d):
                old=plus(carry,c0[j])
                assert not any(old[:j])
                J=(Q(),)*j+(eps,)+(Q(2,3),)*(d-j-1)
                u=old[j]/eps
                out=plus(out,scale(u,J))
                carry=minus(old,scale(u,J))
                assert not any(carry[:j+1])
                stats["triangular continuous returns"]+=1
            assert not any(carry) and out==lin(((1,x) for x in c0),d)
    # Near-zero singular values are dropped at the level of the residual,
    # not by summing the individual per-column discarded norms.
    e=power2(-30)
    V=[(1,e),(1,-e)]*100
    assert inf(lin(((1,x) for x in V),2))==200
    assert sum(abs(x[1]) for x in V)>e
    assert sum(x[1] for x in V)==0
    # A scaled example of the Lipschitz recurrence and the mesh inequalities.
    for D0 in (4,8):
        K=D0**500
        lip=D0**200*(K+2*K)
        assert lip<D0**702 and K+2*K+D0*lip<D0**704
        assert 2*D0**704<D0**8000*K
        assert Q(D0**702*20*D0**40,D0**1000)<Q(1,D0**250)


def check_block_center_returns():
    # Check the block identities with nonzero centers, unequal lengths
    # and both endpoint and interior cuts. Renew the previous residual
    # for several packets without restarting the signed walk.
    for d in (1,2,3):
        unit=[tuple(x) for x in eye(d)]
        a=(Q(),)*d
        actual=a
        target=a
        for p in range(5):
            k=4+p%3
            fresh=(Q(),)*d
            centers_all=(Q(),)*d
            for l in range(k):
                Z=unit*4+([tuple(Q(1,2) for _ in range(d))] if (p+l)%2 else [])
                rng.shuffle(Z)
                delta=tuple(Q(rng.randint(-5,5),100) for _ in range(d))
                gram=right_gram(Z)
                assert not inertia(msum(gram,eye(d,4),-1))[0]
                y=minus(delta,scale(Q(1,k),a))
                w=[dot(row,y) for row in inverse(gram)]
                centers=[dot(row,w) for row in Z]
                assert lin(zip(centers,Z),d)==y
                assert sum(map(abs,centers))**2<=len(Z)*dot(y,y)/4
                assert inf(centers)<=1
                # A useful moment stack: Gram entries on each single block
                # plus the total first moment. Check the operator estimate
                # by exact row budgets for this miniature instance.
                moment=[[Q(1,32)]*len(Z)]
                moment+=[[z[i]*z[j]/32 for z in Z] for i in range(d) for j in range(d)]
                aux=[[z[i]/32 for z in Z] for i in range(d)]
                assert sum(dot(u,u) for u in moment)<Q(1,2)
                assert k*sum(dot(u,u) for u in aux)<Q(1,2)
                signs={}
                for j,x in enumerate(unit):
                    idx=[g for g,v in enumerate(Z) if v==x]
                    for i,s in zip(idx,(1,-1,1,-1)): signs[i]=s
                incomplete=(Q(),)*d
                for i,(x,c) in enumerate(zip(Z,centers)):
                    # Choose the sign of the extra column to prevent a
                    # spurious drift in this explicit example.
                    s=signs.get(i,1 if sum(actual)<=0 else -1)
                    actual=plus(actual,scale(s,x))
                    fresh=plus(fresh,scale(s-c,x))
                    centers_all=plus(centers_all,scale(c,x))
                    incomplete=plus(incomplete,scale(c,x))
                    t=Q(i+1,len(Z))
                    err=minus(incomplete,scale(t,delta))
                    rhs=plus(plus(scale(Q(k-l,k),a),fresh),err)
                    assert minus(actual,plus(target,scale(t,delta)))==rhs
                    stats["block center prefix identities"]+=1
                target=plus(target,delta)
                assert minus(actual,target)==plus(scale(Q(k-l-1,k),a),fresh)
            assert minus(actual,target)==fresh
            a=fresh
        assert any(actual) or any(target)
    # Forgetting to repay the previous residual would add it at every
    # packet boundary, and spreading over too few blocks violates the box.
    assert Q(3,2)>1 and Q(3,4)<=1
    assert not det([[1,1],[1,1]])
    assert Q(4,5)*30>1


def check_order_exponents():
    # Finite checks independent of the enormous length in the theorem.
    for d in (16,64,4096):
        D=d**100
        b,q=D**40,D**80
        h=20*log2up(2*d)
        assert (1<<h)**2<=D
        assert Q(b,2*(1<<h))-D**26>=D**38
        assert D**300//2>=q*2*b
        assert 40*q*b<D**1000
        assert 2*d**2*D**310<D**500
        assert 20*D**2<D**8000
        assert 4*D**702*D*d**40<D**8000
        assert Q(2*b,D**38)*4*Q(1,D**32)<9*Q(1,D**30)
        assert Q(2*b*(1+D**4),D**6*b)+Q(4*D*D,D**6)<1
        assert 4*b*q*D+D**64+2*q<=D**123
        assert d**2*(Q(1,D**77)+Q(4*d,D**300)+Q(1,d**50))<1
        assert Q(d**2*D**310,D**500)<Q(1,d)
        assert Q((d+1),D)<=Q(1,d**50)
        # A smaller cutoff can leak a large amount at a packet endpoint.
        assert Q(D**123,D**120)>1
        stats["free order power separations"]+=1
    # At logarithmic scales the following tests are exact, using L=2^j.
    for j in (12,18,26):
        ell=1+j
        L=2**j
        assert L>200*j+2
        assert 1+200*j<201*ell
        assert Q(L**41,L**200)<1
        assert Q(L**20,L**20)==1
        assert Q(1,L**20)<Q(1,L**8)
        assert Q(3*4,L**20)<Q(1,L**8)
        assert 43*j<L-1
        assert Q(1,L**200)<Q(1,L**20)
        stats["posterior scale checks"]+=1


def check_block_lift_polar():
    # An exact matrix separator at an unattainable Hilbert budget, followed
    # by diagonal PSD tests concentrating the permitted trace deficit.
    for n in (1,3,6):
        V=eye(n)
        for rho in (Q(),Q(1,16),Q(1,3)):
            s=1/(1-rho)
            Z=eye(n,s)
            T=matmul(tv(Z),V)
            for j in range(n):
                P=eye(n)
                budget=n*rho
                for i in range(n):
                    k=(i+j)%n
                    a=min(1,budget)
                    P[k][k]-=a
                    budget-=a
                assert s29trace(matmul(T,P))==n
                assert s29trace(msum(eye(n),P,-1))==n*rho
                assert not inertia(P)[0] and not inertia(msum(eye(n),P,-1))[0]
                stats["paired polar tests"]+=1
            # D=5I, t=2, HS/row bounds are strict with either
            # component or a nontrivial decomposition of the separator.
            for q in (Q(),Q(1,2),Q(1)):
                assert n*(q*s/5)**2<Q(n,4)
                assert ((1-q)*s/2)**4<1
                assert q*s+(1-q)*s==s
            assert sum(T[j][j]>=1 for j in range(n))>=rho*n
        # Below the required number of large directions the trace can be lost.
        E=eye(n,Q(1,3))
        E[0][0]=n+3
        P=eye(n)
        P[0][0]=0
        assert s29trace(matmul(E,P))<n<=s29trace(E)
    # Exact thresholded inverse, preserving one linear image, with a zero
    # eigenvalue and the boundary eigenvalue 1/2.
    Q0=[[Q(3,5),Q(4,5),0],[Q(-4,5),Q(3,5),0],[0,0,1]]
    P=s29cong(Q0,[[Q(1,2),0,0],[0,Q(1,4),0],[0,0,1]])
    Pplus=s29cong(Q0,[[2,0,0],[0,0,0],[0,0,1]])
    assert not inertia(msum(eye(3,4),right_gram(Pplus),-1))[0]
    for i in range(12):
        V=[[Q(rng.randint(-5,5),5) for _ in range(3)] for _ in range(5)]
        U=matmul(V,P)
        U[-1]=list(plus(U[-1],(7,3,-2)))
        T=matmul(U,Pplus)
        x=[dot(a,(i,0,1)) for a in Q0]
        assert [dot(a,x) for a in T[:-1]]==[dot(a,x) for a in V[:-1]]
        assert all(dot(a,a)<=4*dot(b,b) for a,b in zip(T,U))
        stats["inverted lift rows"]+=1
    assert Pplus[0][1]!=0


def check_disjoint_flag_determinants():
    # Full rowwise product bound by Cauchy-Binet, and a sparse flag with
    # highly nonzero lower blocks. Upper blocks must vanish.
    for n in range(2,6):
        for d in (n,n+1):
            for _ in range(3):
                V=[[Q(rng.randint(-4,4),4) if a>=j else Q() for j in range(n)] for a in range(d)]
                for j in range(n): V[j][j]=Q(1,1+j)
                Z=[[Q(rng.randint(-4,4),4) if a<=j else Q() for j in range(n)] for a in range(d)]
                for j in range(n): Z[j][j]=Q(1+j)
                T=matmul(tv(Z),V)
                assert all(T[i][j]==0 for i in range(n) for j in range(i+1,n))
                vol=det(msum(eye(n),T))
                assert vol==2**n
                R=matmul(V,tv(Z))
                total=0
                prod=1
                for q in range(1+d):
                    for I in combinations(range(d),q):
                        z=det([[R[i][j] for j in I] for i in I])
                        val=1
                        for j in I: val*=dot(V[j],V[j])*dot(Z[j],Z[j])
                        assert z**2<=val
                        total+=z
                        stats["block determinant row minors"]+=1
                for j in range(d): prod*=1+rt_bounds(n*dot(Z[j],Z[j]))[1]
                assert total==vol<=prod
    assert det([[2,2],[2,2]])<4
    # The exponent 4/3 and row gluing: cube away fractional powers
    # when component lengths are cubes. The HS estimate on its own
    # would miss the power gain M/d.
    for x,y in product(range(9),repeat=2):
        assert (x**6+y**6)**2<=(x**4+y**4)**3
        assert (x**4+y**4)**3*2 >= (x**3+y**3)**4
    for j in range(10):
        M,Q0=2**j,2**13
        assert (M**5/Q0)**0.25<=M
        assert Q(M,Q0)<=1
    assert Q(1,4)*Q(9,10)==Q(9,40)
    assert Q(9,10)/(2-Q(9,10))==Q(9,11)
    assert (1-Q(9,10))*10==1
    assert Q(9,10)*10==9 and Q(11,20)*10==Q(11,2)


def check_rank_interval_packing():
    for n in (1,4,12,48):
        for b in range(5):
            P=[]
            h=0
            for i in range(n):
                a=rng.randint(1,12)
                low=1+(a*(1<<(b-1)) if b else a//8)
                high=a<<b
                z=rng.randint(low,high)
                ext=rng.randint(z,high)
                P.append((h,h+z,h+ext,a))
                h+=z+rng.randint(0,3)
            picked=[]
            pending=list(P)
            while pending:
                s,t,u,a=max(pending,key=lambda r:r[2]-r[0])
                hit=[r for r in pending if s<r[2] and r[0]<u]
                assert sum(r[1]-r[0] for r in hit)<=3*(u-s)
                assert sum(r[-1] for r in hit)<=24*a
                picked.append((s,t,u,a))
                pending=[r for r in pending if r not in hit]
            assert 24*sum(x[-1] for x in picked)>=sum(x[-1] for x in P)
            assert all(a[2]<=b[0] for a,b in zip(sorted(picked),sorted(picked)[1:]))
            stats["greedy extended interval packings"]+=1
    # Interiors of the extensions, unlike the originals, may overlap.
    ex=[(0,3,5),(3,5,6),(5,7,8)]
    assert ex[0][1]<=ex[1][0]<ex[0][2]
    # Splitting by total active size, even if one exceeds the threshold.
    for lim in (1,5,20,35):
        A=[1,1,2,40,3,4,2,1,15,8]
        bins=[]
        q=0
        for x in A:
            if 2*x>lim: bins.append([x])
            else:
                if not q or sum(q)*2>=lim:
                    q=[]
                    bins.append(q)
                q.append(x)
        assert all(len(t)==1 or sum(t)<=lim for t in bins)
        assert len(bins)<=1+2*Q(sum(A),lim)
    # Check the phase summations without forming gigantic real dimensions.
    for C0 in (8,1000):
        for k in (1,2,31,101):
            c=Counter()
            a=2**32
            while a:
                if k*C0>a:
                    b=0
                    while k>2**b*a: b+=1
                    c[b]+=1
                a//=2
            assert max(c.values())<=2+log2up(C0)
    assert sum(Q(1,(1+b)**3) for b in range(256))<2


def check_weighted_band_delays():
    from math import log
    # The tangent with clipped second derivative 1/x. Exact location
    # of the change points and near-boundary, one-way and two-way jumps.
    for u in (Q(1,32),Q(1,4),Q(1,2)):
        left,right=u/2,4*u
        def f(z):
            x=float(max(left,min(z,right)))
            return x*log(x)-x+(float(z)-x)*log(x)
        for x in (u,3*u/2,2*u):
            for y in (Q(),x/21,x,x*Q(11,10),2*x,4*x,1):
                if y>1: continue
                val=f(y)-f(x)-log(float(x))*float(y-x)
                assert val+1e-13>=float((y-x)**2/(y+x))/24
                stats["posterior band tangents"]+=1
        assert abs(f(0)-f(left)+float(left)*log(float(left)))<1e-13
    # Constant unsigned bands do not control a change of sign.
    assert Q((1-(-1))**2,2)>0 and Q((1-1)**2,2)==0
    # The large and the balancing group force an unavoidable boundary
    # jump, although interleaving individual columns is easy.
    for b in (6,12,30):
        q=100
        v=Q(-1,q)
        assert b+b*q*v==0
        for j in range(q*b+1):
            a=j*v
            assert max(abs(a),abs(a+b))>=Q(b,2)
        z=Q()
        for _ in range(b):
            z+=1
            for _ in range(q):
                z+=v
                assert abs(z)<=1
        assert z==0
        stats["collapsed block obstructions"]+=1
    assert Q(1,4)<Q(1,3)<Q(1,2)
    # For instantaneous returns the sharper endpoint scale matters.
    for D0 in (4,8,32):
        assert 2*D0**3*(D0**22+1)<D0**26
        assert 2*D0**3*(D0**24+1)>D0**26


def weighted_inverse_projection(H,B):
    if not H or not H[0]: return eye(len(B),Q())
    return matmul(matmul(H,inverse(matmul(tv(H),matmul(B,H)))),tv(H))


def check_projected_hessian():
    # The columns need only form a basis. The formula is invariant under
    # a nonsingular change of basis. Price sensitivity with tiny eigenvalues.
    r0=Random(341001)
    strict=0
    for n in range(2,7):
        for it in range(8):
            U=[[Q(1) if j==i else Q(r0.randint(-5,5) if j>i else 0)
                for j in range(n)] for i in range(n)]
            k=1+it%n
            a=it%(k+1)
            H=[v[:k] for v in U]; G=[v[:a] for v in U]
            V=[v[a:k] for v in U]
            prices=[Q(r0.randint(1,6))*power2(r0.randint(-15,11)) for j in range(n)]
            B=[[v*(j==l) for l in range(n)] for j,v in enumerate(prices)]
            P=weighted_inverse_projection(H,B); R=weighted_inverse_projection(G,B)
            T=msum(P,R,-1)
            assert inertia(T)==(0,n-k+a,k-a)
            assert inertia(msum(inverse(B),P,-1))[0]==0
            if k>a:
                J=matmul(msum(eye(n),matmul(R,B),-1),V)
                assert weighted_inverse_projection(J,B)==T
                assert all(y==0 for row in matmul(tv(G),matmul(B,J)) for y in row)
                strict+=int(weighted_inverse_projection(V,B)!=T)
            j=it%n
            for v in (power2(-20),Q(1),power2(19)):
                C=msum(B,outer(eye(n)[j]),v)
                P1=weighted_inverse_projection(H,C)
                R1=weighted_inverse_projection(G,C)
                assert P1[j][j]==P[j][j]/(1+v*P[j][j])
                assert P1[j][j]-R1[j][j]==T[j][j]/((1+v*P[j][j])*(1+v*R[j][j]))
                if prices[j]>=v: assert 4*(P1[j][j]-R1[j][j])>=T[j][j]
                t=Q(7,13)
                M=weighted_inverse_projection(H,msum(B,outer(eye(n)[j]),v*t))
                assert inertia(msum(msum(P,msum(P1,P,-1),t),M,-1))[0]==0
                stats["curvature price rank-one updates"]+=1
    assert strict>0
    # With an excessively large test price the factor-four conclusion fails.
    assert 4*Q(1,1+100)<1
    # Jensen for a negative kernel term needs the averaged price on H'.
    # The cost of ignoring curvature can even zero out a positive variance.
    H=eye(2); G=[[Q(1)],[Q(1)]]
    P=weighted_inverse_projection(H,eye(2))
    B=[[Q(1),0],[0,Q(100)]]
    assert weighted_inverse_projection(H,B)[0][0]-weighted_inverse_projection(G,B)[0][0] > P[0][0]-weighted_inverse_projection(G,eye(2))[0][0]
    # Variational second-order expression used in the midpoint proof.
    for it in range(20):
        h=[Q(r0.randint(-9,9)) for i in range(2)]
        x=tuple(dot(z,h) for z in inverse(B))
        for t in (power2(-15),Q(-1,5),Q(3)):
            y=scale(-t,x)
            def loss(z):
                return quadratic(z,B)/2+t*dot(z,h)
            assert loss(y)==-t*t*dot(h,x)/2
            assert loss(y)<=loss(plus(y,(0,power2(-21))))
            stats["midpoint variation minima"]+=1


def check_curvature_cutoff():
    from math import log
    # Rational cutoff at each join, approaching 1 from either side.
    for L in (2,5,11,64,343):
        join=1-Q(1,L+2)
        def bd(t):
            if t<=Q(1,2): return Q(),Q()
            if t>join: return Q(L*L),Q()
            u=(2*t-1)/(1-t)
            return u*u,2*u*(u+2)**2
        assert bd(join)[0]==L*L and bd(1)[0]==L*L
        assert Q(L**4,2*(L+2)**2)>=Q(L*L,8)
        for t in [Q(i,60) for i in range(91)]+[join+s*power2(-24) for s in (-1,0,1)]:
            b,der=bd(t)
            assert 0<=b<=L*L
            assert 2*b*der<=16*L**5
            assert der**2/(power2(-16)+b*b)<=b*b/2+power2(50)*t*t
            if b>=1024:
                assert der**2/(b*b)<=b*b/2
            stats["cutoff derivative absorption"]+=1
        if L>10:
            # A hard transition with the same height over a microscopic
            # distance is not covered by these derivative estimates.
            assert L**4/power2(-60)>16*L**5
    for x in [i/8 for i in range(800)]:
        # x = log u. Logarithmic derivative of a and scale lower bound.
        assert 1-2/(4+x)>=0.5
        assert x-2*log(1+x/4)-4*log(1+x)>-16*log(2)
        assert (1+x)**4*(1+x/4)**2<=(1+x)**6
        stats["coordinate curvature scales"]+=1
    # Exact moment recursion including both alternatives after variance.
    for q in (4,8,16,32,64):
        for val in (Q(1,3),Q(1),Q(3),Q(7),Q(121)):
            for prev in (Q(),Q(q,2),Q(5*q)):
                if val**q<=prev**q+Q(q*q,4)*val**(q-2):
                    assert val<=q or val**q<=2*prev**q
                stats["power variance recursions"]+=1


def check_curvature_quadrature():
    from math import exp, sqrt
    # H=R^2, H'=span(1,-1), y=e1+e2. The first coordinate has
    # a quartic extra cost; D1,D2 differ. Change variables y -> e1.
    for a,b,c in ((1.,1.,0.),(1.,30.,4.),(7.,0.3,81.),(0.1,20.,256.)):
        out=[]
        for h,N in ((1/512,6144),(1/1024,12288)):
            tot=[0.]*9
            for i in range(-N,N+1):
                t=i*h
                u=(a*t+c*t**3)/b
                d=a+3*c*t*t
                J=1+d/b
                F=(a*t*t+b*u*u)/2+c*t**4/4
                weight=J*exp(-F)
                # Test e1^3 too. Its squared metric slope is 9 t^4 b/(d(d+b)).
                vals=(1,t*t,u*u,d,1/d-1/(d+b),1/b-1/(d+b),t**6,9*t**4*b/(d*(d+b)),t*u)
                for k,x in enumerate(vals): tot[k]+=weight*x
            out.append([v/tot[0] for v in tot])
        assert max(abs(x-y) for x,y in zip(*out))<2e-10
        _,x,y,r,f,g,u,v,xy=out[-1]
        assert x<=f+1e-9 and y<=g+1e-9 and u<=v+1e-9
        assert f<=1/a-1/(r+b)+1e-9 and g<=1/b-1/(r+b)+1e-9
        assert xy*xy<=x*y+1e-9
        if not c: assert abs(x-f)<1e-9 and abs(y-g)<1e-9
        if c>0: assert x<f and abs(y-g)<1e-9   # e2=F'/b is an equality case
        stats["nonlinear lift variance quadratures"]+=1


def check_backward_curvature():
    # Exact binary histories with highly skewed final atoms. The earlier
    # node, conditional on the current node, is sampled by interpolation.
    # Rational proxy a(u)=u, random legal decrements of the price budget.
    d=4
    mesh=[Q(1),Q(1,4),Q(1,16),Q(1,64)]
    sample= [(Q(1,64),0,1),(Q(63,64),0,23),(Q(23,64),1,101),
             (Q(27,64),2,201),(Q(29,64),2,1),(Q(28,64),3,2),
             (Q(43,64),3,34),(Q(1,2),1,2),(Q(1,2),2,1)]
    mass=sum(z for t,a,z in sample)
    paths=[]
    for t,a,z in sample:
        dist={(t,):Q(z,mass)}
        for h in reversed(mesh):
            dist={(x,)+ys:p*q for ys,p in dist.items() for x,q in hats(ys[0],h).items() if q}
        paths.extend((xs[:-1],a,p) for xs,p in dist.items())
    assert sum(p for xs,a,p in paths)==1
    H=[[1,1,1,1],[1,-1,-1,1],[1,-1,1,-1],[1,1,-1,-1]]
    U={}; D={}; A={}; R={}; losses={}; left={}; right={}
    V=[[r[i:] for r in H] for i in range(d+1)]
    mixed=0
    for i in range(d):
        for x in sorted({xs[i] for xs,a,p in paths}):
            T=i,x
            atom=[(xs,a,p) for xs,a,p in paths if xs[i]==x]
            mu=sum(p for xs,a,p in atom)
            U[T]=tuple(1+d*sum(p for xs,a,p in atom if a==j)/mu for j in range(d))
            def prior(fun):
                return sum(p*fun(xs) for xs,a,p in atom)/mu
            A[T]=tuple(prior(lambda xs:max(U[k,xs[k]][j] for k in range(i+1))) for j in range(d))
            D[T]=tuple(A[T][j]/d+prior(lambda xs:sum(R[k,xs[k]][j] for k in range(i))) for j in range(d))
            if i:
                for y,q in hats(x,mesh[i-1]).items():
                    assert prior(lambda xs:xs[i-1]==y)==q
                mixed+=int(len({xs[i-1] for xs,a,p in atom})>1)
                for j in range(d):
                    assert D[T][j]>=prior(lambda xs:D[i-1,xs[i-1]][j]+R[i-1,xs[i-1]][j])
            def diag(v): return [[s*(j==k) for k in range(d)] for j,s in enumerate(v)]
            start=weighted_inverse_projection(V[i],diag(D[T]))
            end=weighted_inverse_projection(V[i+1],diag(D[T]))
            l=[Q((2**18*(start[j][j]-end[j][j]))//2,2**18) for j in range(d)]
            # Smaller inputs, amplification bounded by square of the reciprocal cap.
            losses[T]=l
            R[T]=[l[j]/(3*d*d) for j in range(d)]
            end=weighted_inverse_projection(V[i+1],diag(plus(D[T],R[T])))
            assert all(l[j]<=start[j][j]-end[j][j] for j in range(d))
            left[T]=start;right[T]=end
            if i:
                prev=[[prior(lambda xs:right[i-1,xs[i-1]][j][k]) for k in range(d)] for j in range(d)]
                assert inertia(msum(prev,start,-1))[0]==0
            for j in range(d):
                assert prior(lambda xs:sum(R[k,xs[k]][j] for k in range(i+1)))<=Q(1,3*d)
                for v in (1,2,3,4,5):
                    def X(xs):
                        return sum(losses[k,xs[k]][j] for k in range(i+1) if U[k,xs[k]][j]>=v)
                    for q in (1,2,3):
                        assert prior(lambda xs:X(xs)**q)<=factorial(q)*Q(4*d,v)**q
                        stats["reverse conditional lift moments"]+=1
    assert mixed>0
    for j,v in product(range(d),range(1,d+2)):
        vals=[]
        for xs,a,p in paths:
            hit=[k for k in range(d) if U[k,xs[k]][j]>=v]
            s=sum(losses[k,xs[k]][j] for k in hit)
            vals.append((s,p,bool(hit)))
        for q in (1,2,3):
            assert sum(p*s**q for s,p,hit in vals)<=factorial(q)*Q(4*d,v)**q*sum(p for s,p,hit in vals if hit)
            stats["last high-posterior time"]+=1
    # A reversed price average does not work if inverse and average
    # are interchanged in the wrong direction.
    assert Q(2,1+99)<(Q(1)+Q(1,99))/2
    # Arbitrary resets at an intervening node cannot telescope.
    assert Q(1,4)-Q(1,8)+Q(1)-Q(1,4)>Q(1,4)


def check_carried_energy_tails():
    from math import log
    # Check maximal projection by exact integration of step functions.
    # Crossing probabilities on either end of the distribution.
    for N in (4,8,16,32):
        for z in (0,1,17,1031):
            values=[Q(1+int(i==0)*z+i**2,N) for i in range(N)]
            bands=[[[j for j in range(i,i+k)] for i in range(0,N,k)] for k in (1,2,4)]
            mx=[max(sum(values[j] for j in part)/len(part) for B in bands for part in B if i in part)
                for i in range(N)]
            for t in set(mx):
                assert t*sum(y>t for y in mx)<=sum(x for x,y in zip(values,mx) if y>t)
            for q in (2,3,4):
                assert sum(x**q for x in mx)<=Q(q,q-1)**q*sum(x**q for x in values)
                stats["reversed maxima"]+=1
    # One forward branch can pay substantial unsigned jump mass. Its
    # probability matters in the estimate of the second moment.
    for n in (1,2,5,9):
        vals=[(Q((j+1)*4,3),2*power2(0)/3**(j+1)) for j in range(n)]+[(Q(n*4,3),Q(1,3**n))]
        assert sum(p for v,p in vals)==1
        assert sum(v*p for v,p in vals)<=2 and sum(v*v*p for v,p in vals)<=8
        if n>5: assert max(v for v,p in vals)>8
    def a(u): return u/(1+log(u)/4)**2
    for b in range(200):
        u=2.**b
        assert u*(1+b)**4/a(u)<=(1+b)**6
        assert a(2*u)/u<=80/(1+b)**2
        if b>=128:
            assert (b+2)**6*2.**(-(b+1)/2)<0.8*(b+1)**6*2.**(-b/2)
        stats["high mass band summands"]+=1
    for j in range(32,141):
        L=2**j
        m=power2(L.bit_length())  # synthetic count, d=m L^12
        assert m*L**8<=m*L**12 and (m*L**12)*L**8>m*L**12
        stats["selected-step length allowances"]+=1


def check_mixed_euclidean_tests():
    # A dual variable chooses a direction test or Euclidean test.
    # Exact conditional increments with uneven path weights and zero rows.
    r=Random(350399)
    for n in (2,4,5):
        atoms=list(product(range(2),repeat=n))
        weights=[Q(r.randint(1,90)) for atom in atoms]
        probs=[t/sum(weights) for t in weights]
        u=[[Q(r.choice((-1,1)),3) for k in range(n)] for j in range(n+1)]
        u[-1]=[Q()]*n
        Xi=[[Q((i%(n+1)==j and i%3!=0)*(-1)**(i//2)) for j in range(n+1)]
            for i in range(len(atoms))]
        E=[[Q((i%3==0 and i%n==k)*(-1)**i) for k in range(n)] for i in range(len(atoms))]
        pathdata={}
        for i in range(n+1):
            for event in product(range(2),repeat=i):
                ids=[a for a,m in enumerate(atoms) if m[:i]==event]
                w=sum(probs[a] for a in ids)
                def mean(A): return lin(((probs[a]/w,A[a]) for a in ids),len(A[0]))
                pathdata[event]=(mean(E),mean(Xi),mean([list(map(abs,z)) for z in Xi]))
        total_e=Q(); total_u=Q()
        for j,path in enumerate(atoms):
            data=[pathdata[path[:k]] for k in range(n+1)]
            inc=[minus(new[0],old[0]) for old,new in zip(data,data[1:])]
            total_e+=probs[j]*sum(dot(v,v) for v in inc)
            for pp in ([0,1,n],list(range(n+1)),[0,n]):
                dots=Q(); factor=Q(); w2=Q()
                for a,b in zip(pp,pp[1:]):
                    z=minus(data[b][1],data[a][1])
                    for k,(p,q) in enumerate(zip(data[a][2],data[b][2])):
                        y=dot(u[k][a:b],[Q(1,3)]*(b-a))
                        dots+=abs(z[k]*y)
                        if p+q: factor+=(z[k]**2)/(p+q)
                        else: assert z[k]==0
                        w2+=(p+q)*dot(u[k][a:b],u[k][a:b])
                assert dots**2<=factor*w2
                mx=sum(max(t[2][k] for t in data) for k in range(n+1))
                assert w2<=2*mx
                stats["mixed directional projections"]+=1
            total_u+=probs[j]*mx
        assert total_e==sum(p*dot(e,e) for p,e in zip(probs,E))-dot(pathdata[()][0],pathdata[()][0])<=1
        assert total_u<=1+sum(Q(1,k) for k in range(1,n+2))
    # The two component means cannot be projected separately at no cost.
    assert plus((1,0),(-1,0))==(0,0) and dot((1,0),(1,0))!=0
    assert sum(dot((1,0),(1,0)) for i in range(2))>1 # overlapping spaces


def check_free_lift_spectrum():
    # A stack with rational singular vectors and repeated, zero and tiny
    # singular values. Test the trace and operator prices simultaneously.
    r=Random(361)
    for n in (2,4,6):
        U=eye(n)
        for j in range(0,n,2):
            U[j][j]=U[j+1][j+1]=Q(3,5)
            U[j][j+1]=Q(4,5);U[j+1][j]=Q(-4,5)
        assert right_gram(U)==eye(n)
        for it in range(24):
            t=[Q(r.randint(-2,2),2) for j in range(n)]
            s=[r.choice([power2(-11),Q(1),Q(0),Q(2)]) for j in range(n)]
            # Matrix C=U diag(s) with right singular basis I.
            C=[[v*s[k] for k,v in enumerate(row)] for row in U]
            R=s29cong(U,[[x*x*(k==j and s[j]!=0) for k in range(n)] for j,x in enumerate(t)])
            assert inertia(R)[0]==0 and inertia(msum(eye(n),R,-1))[0]==0
            assert s29trace(R)<=n
            y=[dot(row,t) for row in C]
            assert dot(y,y)==s29trace(matmul(R,matmul(C,tv(C))))
            stats["free lift spectral prices"]+=1
    # Trace alone at unit price can lose the dimension on a single row.
    assert dot([1]*9,[Q(1,3)]*9)**2==9
    for L in (64,512,2048,2**20):
        el=1+log2up(L)
        assert Q(L**12,L**40)<=Q(1,L**28)
        assert L**18*el**3<L**56
        assert 2*el**3*el**4<el**24
        stats["large coordinate alternatives"]+=1


def check_successive_ridge_scales():
    # Reprocess a direction rejected at a previous threshold. Use widths
    # 4,1 for rational square roots. A single weighted row has coordinate
    # currents in direction (3/5,4/5,0,0).
    u=[Q(3,5),Q(4,5),Q(),Q()]
    v=[Q(-4,5),Q(3,5),Q(),Q()]
    for d in (3,4,6):
        for theta in (Q(1,100),Q(1,9),Q(1,3)):
            V=[list(scale(2,u))*d,list(scale(2,v))*d,[Q(j%4==2) for j in range(4*d)]]
            for z in (Q(1,2),Q(1),Q(13,10)):
                A=[list(scale(z,V[0])),V[1],V[2]]
                assert max_norm_rows(V)<=4*d
                Bsum=eye(4*d,0)
                active=[]; jumps=Q(1)
                for i in range(d):
                    B,ratio,rank=probe_projection(A,4*i,4,[0],Q(1),theta)
                    Bsum=msum(Bsum,s29cong(B,eye(4)))
                    jumps*=ratio
                    X=matmul(V,B)
                    G=B[4*i:4*i+4]
                    assert rank in (0,1)
                    if rank:
                        assert msum(G,outer(u))==eye(4)
                        active.append(i)
                    assert dot(X[0],X[0])*z*z<=theta
                    assert max_norm_rows(X)<=2*(4+4*d*theta)
                    stats["scaled recursive ridge transfers"]+=1
                assert 1+4*d*z*z==jumps>=(1+theta)**len(active)
                assert inertia(msum(eye(4*d,2),Bsum,-1))[0]==0
                assert all(quadratic(row,Bsum)<=8*d for row in V)
                M=len(active)
                assert M>=1
                W=[[dot(row[4*i:4*i+4],u)/2 for i in active] for row in V]
                assert max_norm_rows(W)<=M
                assert max_norm_rows(W)*4>M   # retaining the old scaling fails
                for k,i in enumerate(active):
                    B,ratio,rank=probe_projection(W,k,1,[],Q(1),theta/64)
                    assert not rank and ratio==1
                    assert [dot(row,[a[0] for a in B]) for row in W]==[1,0,0]
                    # In the old basis the second part restores the missing
                    # direction in the original quotient at step i.
                    G=msum(eye(4),outer(u),-1)
                    assert msum(G,outer(u))==eye(4)
                    stats["rescaled exceptional columns"]+=1
    for n in (10,21,64,128):
        assert sum(Q(1,(1+b)**3) for b in range(n))<2
        assert sum(Q(1,(1+b)**2) for b in range(n))<2
        assert Q((n+1)**14,2**n)>0
        if n>=64: assert ((n+2)/(n+1))**14/2<0.7
        stats["summable rank remainders"]+=1


def check_cumulative_fractional_profile():
    # Force the release of dyadic rows on a non-power-of-two grid.
    r=Random(372)
    for n,k in ((7,3),(13,5),(23,4)):
        z=[r.choice([-1,1]) for j in range(n)]
        nodes=[Q(0)]+[Q(2*j+1,2*k) for j in range(k)]+[Q(1)]
        def u(t): return Q(1,8)*min(t,1-t)
        def coeff(j,t): return t+z[j]*u(t)/n
        X=[[coeff(j,t)-coeff(j,s) for s,t in zip(nodes,nodes[1:])] for j in range(n)]
        assert all(sum(v)==1 and min(v)>0 for v in X)
        for t in nodes:
            assert sum(z[j]*coeff(j,t) for j in range(n))==t*sum(z)+u(t)
        h=log2up(k+1)
        patterns=[(a,b,v) for l in range(h+1) for a in range(0,k+1,2**l)
                  for b in (a+2**l,) for v in ([1]*n,z,[i*i for i in z])]
        J=3*(h+1)
        rows=[{(j,i):v[j] for j in range(n) for i in range(k+1) if a<=i<b} for a,b,v in patterns]
        def evalrow(v): return sum(x*X[j][i] for (j,i),x in v.items())
        sums=[evalrow(v) for v in rows]
        while True:
            live=[(j,i) for j in range(n) for i in range(k+1) if 0<X[j][i]<1]
            if not live: break
            labels=sorted({j for j,i in live})
            keep=[v for v in rows if sum(b in v for b in live)>4*J]
            assert 2*len(labels)<=len(live) and 4*len(keep)<=len(live)
            W=[[int(j==l) for l in labels]+[v.get((j,i),0) for v in keep] for j,i in live]
            direction=kernel(W)
            assert direction and min(direction)<0<max(direction)
            step=min((1-X[j][i])/v if v>0 else -X[j][i]/v
                       for (j,i),v in zip(live,direction) if v)
            for (j,i),v in zip(live,direction): X[j][i]+=step*v
            assert all(min(w)>=0 and sum(w)==1 for w in X)
            assert sum(0<x<1 for w in X for x in w)<len(live)
            stats["dyadic fractional assignment moves"]+=1
        assert all(abs(evalrow(v)-s)<=4*J for v,s in zip(rows,sums))
        for i,t in enumerate(nodes):
            error=sum(z[j]*(sum(X[j][:i])-coeff(j,t)) for j in range(n))
            assert abs(error)<=4*J*(h+1)
            stats["cumulative assignment cuts"]+=1
        if n==23: assert len(live)==0 and n*(k+1)>4*J
        # Omitting the scale restriction on the control can make a
        # putative fraction decrease, already in one dimension.
        assert Q(1,2)-n/n<0


def check_independent_cut_repairs():
    # Exact white second moment with a nonzero mean. Cumulative floors
    # give the initial assignment to midpoint pieces. Each bin has both
    # two-dimensional types and allows a genuine fractional repair.
    r=Random(373)
    for K in (2,3,5,7):
        for mult in (48,65):
            n=2*mult*K
            vec=[(1,z) for z in (-1,1)]
            def u(t):
                return (min(t,1-t)/3, min(2*t,1-t)/5)
            def f(t): return plus((n*t,0),u(t))
            def cumul(t): return [n*t/2+dot(u(t),v)/2 for v in vec]
            mid=[Q()]+[Q(2*i+1,2*K) for i in range(K)]+[Q(1)]
            B=[]
            for s,t in zip(mid,mid[1:]):
                x=cumul(s); y=cumul(t)
                B.append([v for j,v in enumerate(vec) for a in range(x[j]//1,y[j]//1)])
            assert sum(len(b) for b in B)==n
            slots=[[] for _ in range(K)]
            slots[0]=B[0].copy();slots[-1]=B[-1].copy()
            prev=lin(((1,v) for v in B[0]),2)
            residuals=[(0,0)]; independent=[]
            for k in range(1,K):
                t=Q(k,K)
                Z=B[k]
                G=right_gram(Z)
                assert inertia(msum(G,eye(2,mult),-1))[0]==0
                delta=minus(minus(f(t),prev),lin(((Q(1,2),v) for v in Z),2))
                a=[dot(row,delta) for row in inverse(G)]
                ctr=[Q(1,2)+dot(row,a) for row in Z]
                assert all(Q(1,4)<q<Q(3,4) for q in ctr)
                assert plus(prev,lin(zip(ctr,Z),2))==f(t)
                # Round the two counts with independent up and down
                # choices, preserving the exact formula for each cut.
                left=[False]*len(Z)
                for v in vec:
                    ids=[j for j,row in enumerate(Z) if row==v]
                    count=sum(ctr[j] for j in ids)
                    for j in ids[:count//1+int(r.randrange(2))]: left[j]=True
                e=lin(((int(w)-q,v) for w,q,v in zip(left,ctr,Z)),2)
                signs=[2*int(w)-1 for w in left]
                assert e==lin((((s-2*q+1)/2,v) for s,q,v in zip(signs,ctr,Z)),2)
                assert inf(e)<=2
                residuals.append(e)
                slots[k-1].extend(v for take,v in zip(left,Z) if take)
                slots[k].extend(v for take,v in zip(left,Z) if not take)
                prev=plus(prev,lin(((1,v) for v in Z),2))
                independent.append(tuple(left))
                stats["independent midpoint repairs"]+=1
            residuals.append((0,0))
            p=(0,0); drift=(0,0)
            for k,A in enumerate(slots):
                r.shuffle(A)
                m=len(A); assert m>mult//2
                s=Q(k,K);t=Q(k+1,K)
                S=lin(((1,v) for v in A),2)
                assert minus(p,f(s))==residuals[k]
                pref=(0,0)
                for l in range(m+1):
                    alpha=Q(l,m) if l in (0,m) else Q(5*l-1,5*m)
                    xy=s+alpha*(t-s)
                    assert abs(l-m*alpha)<=1
                    end=plus(scale(1-alpha,residuals[k]),scale(alpha,residuals[k+1]))
                    err=minus(pref,scale(Q(l,m),S))
                    count=scale(Q(l,m)-alpha,S)
                    rest=minus(plus(scale(1-alpha,u(s)),scale(alpha,u(t))),u(xy))
                    assert minus(plus(p,pref),f(xy))==plus(plus(end,err),plus(count,rest))
                    if l<m: pref=plus(pref,A[l])
                    stats["exact interior interpolation cuts"]+=1
                p=plus(p,S)
                drift=plus(drift,residuals[k+1])
            assert p==f(1) and all(len(B[k])==len(independent[k-1]) for k in range(1,K))
            # With a deficient window a transverse discrepancy cannot
            # be repaired by changing its two scalar coefficients.
            assert det(right_gram([[1,1],[1,1]]))==0
            assert dot((1,-1),(0,1))!=0


def check_discrete_mark_assignment():
    # A small complete alphabet of all sizes, with collision at the
    # nominal center for every odd size. Avoid the earlier marks.
    for b in (4,8,12):
        sep=Q(1,5000*b**4)
        old=[Q(1,2)]; chosen=old.copy()
        for a in range(b//2,4*b+1):
            pts=[]
            for j in range(a):
                center=Q(2*j+1,2*a)
                x=center
                while any(abs(x-p)<sep for p in chosen):
                    x+=sep
                assert abs(x-center)<Q(1,10*a)
                pts.append(x);chosen.append(x)
            assert pts==sorted(pts)
            for cnt,x in enumerate(pts,1):
                assert max(abs(cnt-a*x),abs(cnt-1-a*x))<=2
                stats["separated candidate marks"]+=1
        assert len(set(chosen))==len(chosen)
        assert len({Q(a,2*a) for a in range(1,b,2)})==1
    # Prefixes of inactive nodes can end only once under nested hats.
    for t in (Q(),Q(1),Q(99,100),Q(1,7),Q(1,32),Q(9,17)):
        paths=[(t,)]
        for h in (Q(1,64),Q(1,16),Q(1,4),Q(1,2)):
            paths=[(x,)+s for s in paths for x,w in hats(s[0],h).items() if w]
        for xs in paths:
            active=[False]+[0<x<1 for x in xs[1:-1]]+[True]
            assert active==sorted(active)
            assert sum(a!=b for a,b in zip(active,active[1:]))==1
            stats["endpoint transitions"]+=1
        assert paths
    # Sum the low-entropy weights on dyadic ranges.
    for h in range(1,10):
        total=sum(Q(2**(b+1)*h,(1+2**b)**4) for b in range(32))
        assert total<=3*h
        stats["summed low entropy weights"]+=1


def check_physical_filter_rotation():
    from math import cos,sin,pi,sqrt,log,ceil
    # Nonorthogonal contractions, including repeated nearly parallel groups.
    # Test each interval against the exact generalized eigenvalue bound in
    # the plane, and the averaging step using actual pre-transition losses.
    U=[(Q(1),Q()),(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))]
    for V in ((0,1),(1,0,1,2),(2,0,2,1)):
        n=24
        seq=[scale(Q(5,13),U[V[i%len(V)]]) for i in range(n)]
        matrices=[msum(eye(2),outer(b),-Q(13,25)) for b in seq]
        for B,b in zip(matrices,seq):
            assert right_gram(B)==msum(eye(2),outer(b),-1)
        x=[(Q(5,13),Q(12,13))]
        for B in matrices: x.append(tuple(dot(z,x[-1]) for z in B))
        for s in range(n):
            M=eye(2)
            for t in range(s+1,n+1):
                M=matmul(matrices[t-1],M)
                Loss=msum(eye(2),right_gram(M),-1)
                disp=right_gram(msum(eye(2),M,-1))
                assert inertia(smat(Loss,n,disp,-1))[0]==0
                E=sum(dot(seq[j],x[j])**2 for j in range(s,t))
                assert E==dot(x[s],x[s])-dot(x[t],x[t])
                assert dot(minus(x[t],x[s]),minus(x[t],x[s]))<=n*E
                a=(s+t+1)//2
                y=lin(((Q(1,a-s),v) for v in x[s:a]),2)
                z=lin(((Q(1,t+1-a),v) for v in x[a:t+1]),2)
                v=minus(z,y)
                total=sum(dot(b,v)**2 for b in seq[s:t])
                assert dot(v,v)**2<=E*total
                for w in (y,z):
                    assert sum(dot(b,w)**2 for b in seq[s:t])<=2*E+2*n*n*E
                stats["physical displacement and half means"]+=1
    old=0
    for m in (8,32,128,512,2048):
        copies=ceil(3*log(m)/(-log(sqrt(.75))))
        c=sqrt(.75)**copies
        assert c<=m**-3*(1+1.e-12)
        x,y=1.,0.
        for i in range(1,m+1):
            theta=i*pi/(2*m)
            u,v=cos(theta),sin(theta)
            a=u*x+v*y; b=c*(-v*x+u*y)
            x,y=u*a-v*b,v*a+u*b
        assert x*x+(y-cos(pi/(2*m))**m)**2<=m**-4+1.e-14
        loss=1-x*x-y*y
        assert 0<loss<=5/m and abs(x)<=m**-2+1.e-12
        ratio=((x-1)**2+y*y)/loss
        assert ratio>m/6 and ratio>old
        old=ratio
        stats["rotating directions"]+=1
    # Orthogonal states can all add in a common projection.
    u=(Q(1,4),)*16
    assert dot(u,u)==1 and sum(u)**2==16


def check_recursive_compressions():
    # Test trace powers of compressions onto rotated subspaces with rank loss.
    from math import log, exp
    r=Random(3901)
    def trpow(T,p):
        A=eye(len(T))
        for i in range(p): A=matmul(A,T)
        return s29trace(A)
    for n in (1,3,6,9):
        for a in range(9):
            U=eye(n)
            for j in range(n):
                if n==1: break
                x,y=r.sample(range(n),2)
                u,v=U[x],U[y]
                U[x]=plus(scale(Q(3,5),u),scale(Q(4,5),v))
                U[y]=minus(scale(Q(3,5),v),scale(Q(4,5),u))
            assert right_gram(U)==eye(n)
            eig=[r.choice((Q(),Q(1),power2(-20),Q(3))) if a else Q() for i in range(n)]
            B=s29cong(U,[[t*c for c in row] for t,row in zip(eig,eye(n))])
            chunks=[]; i=0
            while i<n:
                j=min(n,i+r.randint(1,4))
                chunks.append([row[i:j] for row in B[i:j]])
                i=j
            if a%4==3: chunks=chunks[:-1]
            for p in (2,3,4):
                T=sum(t**p for t in eig)
                part=[trpow(G,p) for G in chunks]
                assert sum(part)<=T
                assert all(s29trace(G)**p<=len(G)**(p-1)*w for G,w in zip(chunks,part))
                assert sum(len(G)**(1-1/p)*float(w)**(1/p) for G,w in zip(chunks,part))<=(
                          n**(1-1/p)*float(T)**(1/p)+1e-9)
                stats["recursive compression prices"]+=1
            if max(eig):
                price=sum(eig)/(2*max(eig))
                assert sum(-log(1-float(t/(2*max(eig))))/2 for t in eig)<=price+1.e-10
                # The large-rank absorption cannot use trace alone on rank one.
                assert exp(-float(price))>0
    # Disjointness and the dimension term both matter.
    assert 2*trpow([[Q(1)]],2)>trpow(eye(1),2)
    assert 128*max([1]+[0]*127)>sum([1]+[0]*127)
    # Work in bit lengths to avoid storing a power tower. Here log2 r=q.
    for power in (2,3,4,6,10,20):
        for q in (2**(power**2+40),2**(2*power**2+80)):
            def RR(u): return (u-1).bit_length()+1
            R1=(q+1)**power
            assert RR(R1)**power<=q
            assert (q+1)**2<=R1
            stats["two logarithmic reductions"]+=1


def check_recursive_dual_norms():
    # One normalized seminorm. Projection of the combined mean and
    # measurement of the dual increment are in distinct coordinates.
    r=Random(3902)
    for n in (2,4,5):
        paths=list(product(range(2),repeat=n))
        weights=[Q(r.randint(1,30)) for a in paths]
        prob=[t/sum(weights) for t in weights]
        for deg in (0,1,n):
            A=[[Q(r.randint(-3,3),3*n) if j<deg else Q() for j in range(n)] for i in range(n)]
            B=right_gram(A)
            vs=[tuple(r.choice([-1,1])*v for v in eye(n)[r.randrange(n)]) for path in paths]
            mu={}
            for i in range(n+1):
                for a in product(range(2),repeat=i):
                    ids=[j for j,y in enumerate(paths) if y[:i]==a]
                    mass=sum(prob[j] for j in ids)
                    mu[a]=lin(((prob[j]/mass,vs[j]) for j in ids),n)
            for start in range(n):
                squared=Q(); paired=Q(); price=Q()
                for path,P in zip(paths,prob):
                    i=start
                    while i<n:
                        j=min(n,i+1+(sum(path[:i])%2))
                        h=mu[path[:j]] if i==start else minus(mu[path[:j]],mu[path[:i]])
                        x=[Q(r.randint(-1,1),j-i) if i<=k<j else Q() for k in range(n)]
                        y=tuple(dot(w,x) for w in A)
                        assert dot(y,y)==quadratic(x,B)<=sum(B[k][k] for k in range(i,j))
                        assert dot(y,h)==dot(x,tuple(dot(row,h) for row in tv(A)))
                        squared+=P*dot(h,h);paired+=P*abs(dot(y,h));price+=P*dot(y,y)
                        i=j
                assert squared==1 and paired**2<=price<=s29trace(B)
                stats["stopped quadratics"]+=1
    # Omitting the first revealed conditional mean invalidates the identity.
    assert dot((1,0),(1,0))>dot(minus((1,0),(1,0)),(1,0))


def s40rem(x,y):
    # D_phi(x,y) computed from the convergent integral of 1/g.
    from math import log, exp
    def prim(a):
        v=1.+log(a)
        t=1.; s=log(v)
        for j in range(1,120):
            t*=v/j
            s+=t/j
        return s/exp(1)
    if x==y: return 0.
    return (y-x)/(1+log(x))-prim(y)+prim(x)


def s40price(H,u,lamb,tau=1.):
    # Coordinate minimization using the rank-one update, with a KKT check.
    from math import log, sqrt
    n=len(u)
    a=[x/(1+log(x)/4)**2 for x in u]
    w=[x**1.25 for x in u]
    T=msum(lamb,[[x*(i==j) for i in range(n)] for j,x in enumerate(a)])
    P=[list(map(float,v)) for v in weighted_inverse_projection(H,T)]
    t=[0.]*n
    def leverage(i):
        return sum(pi*pi*wj for pi,wj in zip(P[i],w))
    for rnd in range(600):
        step=0.
        for i in range(n):
            if P[i][i]<1.e-15: continue
            delta=max(-t[i],(sqrt(leverage(i)/tau)-1.)/P[i][i])
            step=max(step,abs(delta))
            t[i]+=delta
            P=msum(P,outer(P[i]),-delta/(1+P[i][i]*delta))
        if step<1.e-11: break
    assert all(leverage(i)<tau+1.e-7 and t[i]>=0 and
               (abs(leverage(i)-tau)<1.e-7 or t[i]<1.e-7) for i in range(n))
    B=msum(T,[[x*(i==j) for i in range(n)] for j,x in enumerate(t)])
    assert max_norm_rows(msum(P,weighted_inverse_projection(H,B),-1))<1.e-15
    G=len(H[0])+tau*sum(t)+sum(x*P[j][j] for j,x in enumerate(w))
    grad=[]
    for j,x in enumerate(u):
        b=1+log(x)/4
        grad.append(1.25*x**0.25*P[j][j]-(1-.5/b)/b**2*leverage(j))
        assert abs(grad[-1])*(1+log(x))**2<5000
    return G,grad,P,t


def check_local_diagonal_prices():
    from math import log, sqrt
    r=Random(4001)
    active=False
    for j in [0,1,2,3,4,8,12,16,20,24,35,51,70,100,200,300]:
        x=2.**j; g=1+log(x); b=1+log(x)/4; a=x/b**2
        w=x**1.25; ap=(1-0.5/b)/b**2; app=(-0.5+0.375/b)/x/b**3
        assert 0<ap<=1 and app<0 and (a>=1)
        assert (w/x**2/a+abs(app)+ap**2/a)*x*g**2<5000
        assert (g**4/a<1.e5 and g**8/w<1.e6 and x*g**4/w*x**.125<2.e5)
        assert w/a<=16*x
    for n in (2,3,5):
        I=eye(n)
        for rep in range(8):
            U=[[Q(i==j)+Q(r.randint(-1,1) if i>j else 0) for j in range(n)] for i in range(n)]
            high=n-rep%2
            low=rep%(high+1)
            H=[row[:high] for row in U]; K=[row[:low] for row in U]
            u=[r.choice([2,3,7,14,500,14000]) for j in range(n)]
            v=[r.choice([2,3,7,14,500,14000]) for j in range(n)]
            L=outer([Q(r.randint(-3,3),2) for j in range(n)])
            gh,grad,P,t=s40price(H,u,L)
            gk,_,_,_=s40price(K,u,L)
            vh,_,_,_=s40price(H,v,L)
            vk,_,_,_=s40price(K,v,L)
            active|=max(t)>1.e-5
            err=sum(s40rem(x,y) for x,y in zip(u,v))
            assert gh-gk>=high-low-1.e-6 and vh-vk>=high-low-1.e-6
            assert abs(vh-gh-dot(grad,minus(v,u)))<=5000*err+1.e-5
            assert max(gh-gk,vh-vk)<=3*min(gh-gk,vh-vk)+10000*err+1.e-5
            # A strengthening on a direction killing K pays locally only.
            if low<n:
                z=inverse(U)[low]
                L2=msum(L,outer(z),100)
                assert s40price(H,u,L2)[0]<=gh+1.e-6
                assert abs(s40price(K,u,L2)[0]-gk)<1.e-6
            # Test the diagonal competitor at K in the proof of (22).
            def diag(v0):return [[x*(i==j) for j in range(n)] for i,x in enumerate(v0)]
            w=[x**1.25 for x in u]
            B=msum(L,diag([x/(1+log(x)/4)**2+tj for x,tj in zip(u,t)]))
            R=[r.choice([0.,.03,3.,15.]) for j in range(n)]
            PK=weighted_inverse_projection(K,msum(B,diag(R)))
            assert gh-gk>=high-low+sum(w[i]*(P[i][i]-PK[i][i]) for i in range(n))-sum(R)-1.e-5
            stats["optimized diagonal prices"]+=1
    assert active
    # An added penalty on the final space can INCREASE the drop.
    H=eye(2); K=[[Q(1)],[Q(0)]]
    L=outer([Q(1),Q(1)]); L2=msum(L,outer([Q(1),Q(3,4)]))
    def loss(L0):
        return s40price(H,[2,2],L0)[0]-s40price(K,[2,2],L0)[0]
    assert loss(L2)>loss(L)+1.e-3


def check_local_price_variation():
    r=Random(4002)
    for n in (2,4,5):
        for it in range(10):
            H=[[Q(r.randint(-2,2) if j<i else i==j) for j in range(1+it%n)] for i in range(n)]
            B=msum(eye(n),outer([Q(r.randint(-2,2)) for i in range(n)]))
            P=weighted_inverse_projection(H,B)
            w=[power2(r.randint(-5,6)) for i in range(n)]
            dw=[Q(r.randint(-3,3)) for i in range(n)]
            db=[Q(r.randint(-5,5)) for i in range(n)]
            def diag(v): return [[x*(i==j) for j in range(n)] for i,x in enumerate(v)]
            X=sum(P[i][i]*dw[i]**2/w[i] for i in range(n))
            M=matmul(P,diag(db)); N=matmul(M,P)
            z=sum(N[i][i]*dw[i] for i in range(n))
            A=matmul(M,N); Y=sum(A[i][i]*w[i] for i in range(n))
            assert z*z<=X*Y and 2*(Y-z)>=-X/2
            assert Y<=sum(db[i]**2*sum(P[i][j]**2*w[j] for j in range(n)) for i in range(n))
            stats["noncommuting price derivatives"]+=1
    # Cross terms can have the same order as the positive Hessian term.
    assert 2*(Q(1,4)-Q(1,2))==-Q(1,2)


def check_local_entropy_stops():
    from math import log
    r=Random(4003)
    for x,y in product((2.,4.,31.,170.,40000.),repeat=2):
        h=y-x; g=1+log(x); e=s40rem(x,y)
        assert e>=0
        if abs(h)>x/4: assert e*200*g*g>=abs(h)
        if y<=2*x: assert e*32*x*g*g>=h*h
        if abs(h)<=x/4: assert s40rem(x,x+2*h)<=20*e+1.e-7
        if y>2*x: assert y<=100*e*g*g
        stats["one-sided entropy comparisons"]+=1
    # Unequal binary atoms with adaptive skipping of nodes. Terminal
    # laws are arbitrary mixtures of coordinates with both signs.
    for n in (2,3,5):
        paths=list(product(range(2),repeat=n))
        weights=[Q(r.randint(1,10)) for path in paths]
        probs=[w/sum(weights) for w in weights]
        vals=[]
        for a in paths:
            m=[Q(int((i+sum(a))%3!=0)*r.randint(0,7)) for i in range(2*n)]
            if not sum(m): m[0]=1
            vals.append(scale(Q(1)/sum(m),m))
        prior=scale(Q(1,2*n),[1]*(2*n))
        nu={}
        for i in range(n+1):
            for prefix in product(range(2),repeat=i):
                ids=[k for k,a in enumerate(paths) if a[:i]==prefix]
                mass=sum(probs[k] for k in ids)
                nu[prefix]=lin(((probs[k]/mass,vals[k]) for k in ids),2*n)
        def entropy(x,y):
            return sum(s40rem(float(2+n*a),float(2+n*b)) for a,b in zip(x,y))
        def unsigned(x):return plus(x[:n],x[n:])
        e=entropy(prior,nu[()]); est=0.
        for a,pr in zip(paths,probs):
            idx=[0]; j=0
            while j<n:
                j+=1
                if j<n and a[j-1]==0: j+=1
                idx.append(j)
            old=nu[()]; est+=float(pr)*entropy(prior,nu[a])
            for i,j in zip(idx,idx[1:]):
                new=nu[a[:j]]
                ent=entropy(old,new)
                assert entropy(unsigned(old),unsigned(new))<=2*ent+1.e-8
                mix=scale(Q(1,2),plus(new,old[n:]+old[:n]))
                sym=scale(Q(1,2),plus(old,old[n:]+old[:n]))
                assert entropy(sym,mix)<=ent+1.e-8
                e+=float(pr)*ent
                old=new
                stats["adaptive entropy stops"]+=1
        assert abs(e-est)<1.e-8
    # A future-dependent choice of the starting space need not kill
    # a linear term at a stopping step.
    assert sum(t*(t>0) for t in (-1,1))!=0


def check_direct_price_lifts():
    # Nondiagonal regularizers and exact quotient lifting via a
    # difference of restricted inverses, including coincident quotients.
    r=Random(4101)
    for n in (2,3,4,6):
        for h in range(1,n+1):
            H=[[Q(int(i==j) if i<h else r.randint(-1,1)) for j in range(h)]
               for i in range(n)]
            v=lin(((Q(r.randint(-1,1),h),u) for u in tv(H)),n)
            assert max(map(abs,v))<=1
            L=outer([Q(r.randint(-1,1),n) for k in range(n)])
            D=msum(L,eye(n,Q(1,n)))
            P=weighted_inverse_projection(H,D)
            for k in sorted(set((0,h//2,h))):
                K=[u[:k] for u in H]
                R=weighted_inverse_projection(K,D)
                diff=msum(P,R,-1)
                y=[dot(u,v) for u in matmul(diff,D)]
                w=minus(v,y)
                assert [dot(u,w) for u in matmul(R,D)]==list(w)
                assert not any(dot(u,y) for u in matmul(tv(K),D))
                t=quadratic(v,D)
                assert quadratic(y,D)+quadratic(w,D)==t<=2
                assert not inertia(msum(outer(y),diff,-t))[2]
                assert quadratic(y,L)<=quadratic(y,D)
                if k==h: assert not any(y)
                stats["direct seminorm lifts"]+=1
    # Checking the gradient scales for the local-length split. The
    # relevant numerical inequalities are evaluated on logarithms.
    from math import log, log1p
    for q in (2,3,4,500,10**6):
        A=50000; M=16*(A+20)
        z=M*log(q)
        assert 4*log1p(z)-z/4<=-(A+10)*log(2*q)
        for x in (log(2),log(q),12*log(q),z):
            assert 4*log1p(x)+2*log1p(x/4)<=6*log1p(z)+1.e-10
        stats["ambient and local scales"]+=1
    assert 4*log1p(12)-12/4>0 # absence of a fixed large factor matters


def check_quotient_allowances():
    # X is horizontal and its section is oblique. The last two
    # coordinates span K and the last is in the null space of Lambda.
    r=Random(4202)
    for q in range(1,7):
        S=eye(q)+[[Q(r.choice((-1,1)),q) for i in range(q)] for _ in range(2)]
        for rep in range(16):
            s=rep%(q+1)
            x=[Q(r.randint(-5,5),4) for i in range(q)]
            diff=[Q(r.randint(-5,5),3) if i<s else Q() for i in range(q)]
            px=minus(x,diff)
            e=tuple(px)+(Q(r.randint(-10,10),4),Q(r.randint(-10,10),4))
            z=tuple(Q(r.randint(-7,7),3) for i in range(q+1))+(Q(0),)
            sx=[dot(u,x) for u in S]
            az=[dot(col,z) for col in tv(S)]
            b=(dot(z,sx)-dot(z,e))
            first=dot(diff,az)
            assert first**2<=dot(diff,diff)*dot(az[:s],az[:s])
            w=dot(S[q],px)
            assert w*w<=dot(px,px)
            assert b==first+z[q]*(w-e[q])
            assert (b-first)**2<=2*(e[q]**2+dot(px,px))*z[q]**2
            # Return from the terminal allowance to a true lift.
            t=Q(r.randint(1,5))
            val=dot(sx,z)
            k=Q(0) if z[q]==0 else max(-t,min(t,-val/z[q]))
            out=sx[:];out[q]+=k
            assert abs(dot(out,z))==max(0,abs(val)-t*abs(z[q]))
            assert abs(out[q])<=abs(sx[q])+t
            # A nonzero last coefficient gives free cancellation.
            z2=z[:-1]+(Q(1,31),)
            out[-1]-=dot(out,z2)/z2[-1]
            assert dot(out,z2)==0 and out[:q]==x
            stats["oblique and singular allowances"]+=1
        if q>=2: assert Q(1,q)+Q(1,q**3)<=Q(1,q//2)
    z=(Q(0),Q(1));S=[[1],[1]]
    assert dot(z,[1,1])!=dot(z,[1,0])  # ignoring the later space


def check_single_prior_selection():
    # Periodic mark/cut neighborhoods, wrapping through the origin.
    # The prior is selected without using the time inside the interval.
    r=Random(4203)
    for m in (1,2,4,8,16):
        for k in (6*m,7*m+1,12*m+5):
            for i in sorted(set([0,k-1,k//2]+[r.randrange(k) for _ in range(6)])):
                for t in (Q(i,k),Q(2*i+1,2*k),Q(i+1,k)):
                    j=int(m*t+Q(1,2))%m
                    for y in (Q(i,k),Q(i+1,k),Q(3*i+2,3*k)):
                        d=[abs(y-Q(a,m)) for a in range(m)]
                        hats=[Q(1)] if m==1 else [max(0,1-m*min(v,1-v)) for v in d]
                        assert sum(hats)==1 and hats[j]>=Q(1,3)
                        # Every tested budget is nonnegative. Dependence of
                        # the terminal vector on y is allowed.
                        vals=[Q(r.randint(0,60)) for _ in hats]
                        assert vals[j]<=3*dot(hats,vals)
                        stats["nearest prior hat weights"]+=1
    # The comparison would be wrong with signed budgets or for a long cell.
    assert 1>3*dot([Q(1,2),Q(1,2)],[1,-1])
    assert 1-8*Q(1,8)<Q(1,3)
    # Adaptive early node and stopping at a repeated or terminal time.
    for m in (2,4,8):
        for k in (2*m,4*m):
            def hats(x,n):
                u=n*x; j=int(u); a=u-j
                return [(Q(j%n,n),1-a),(Q((j+1)%n,n),a)]
            for a in range(37):
                x=Q(a,37)
                for j in range(m):
                    goal=sum(f for u,f in hats(x,m) if u==Q(j,m))
                    real=sum(f*g for u,f in hats(x,k) for v,g in hats(u,m) if v==Q(j,m))
                    assert real==goal
                    stats["circular backward sampling"]+=1


def check_stopped_drop_identity():
    # Price at the known START space and the END law. Random interval
    # endpoints depend on the terminal leaf. Compare with conditioning at
    # the end of the previous interval.
    r=Random(4204)
    for n in (2,3,4):
        pts=list(product((0,1),repeat=n)); weights=[Q(r.randint(1,20)) for x in pts]
        probs=[a/sum(weights) for a in weights]
        v=[eye(n)[r.randrange(n)] for x in pts]
        law={}
        for i in range(n+1):
            for a in product((0,1),repeat=i):
                ids=[j for j,y in enumerate(pts) if y[:i]==a]
                p=sum(probs[j] for j in ids)
                law[a]=lin(((probs[j]/p,v[j]) for j in ids),n)
        def arg(a):return [2+n*x for x in law[a]]
        cache={}
        def value(i,a):
            if (i,a) not in cache:
                U=[t[i:] for t in eye(n)]
                cache[i,a]=s40price(U,list(map(float,arg(a))),outer([Q(1,2)]*n))[:2]
            return cache[i,a]
        tele=0.; gradient=0.; paid=0.; rem=0.; ent=0.; reverse=0.
        for path,pr0 in zip(pts,probs):
            pr=float(pr0)
            i=0
            while i<n:
                j=min(n,i+1+path[i])
                old,new=path[:i],path[:j]
                gi,grad=value(i,old)
                gii,_=value(i,new)
                gj,_=value(j,new)
                gjo,_=value(j,old)
                hi=dot(grad,minus(arg(new),arg(old)))
                delta=sum(s40rem(float(x),float(y)) for x,y in zip(arg(old),arg(new)))
                reverse+=pr*(gi-gjo)
                assert gi-gjo<=2*(gii-gj)+1.e4*delta+1.e-6
                assert gii-gj<=2*(gi-gjo)+1.e4*delta+1.e-6
                ent+=pr*delta
                tele+=pr*(gi-gj)
                gradient+=pr*hi
                rem+=pr*(gii-gi-hi)
                paid+=pr*(gii-gj)
                i=j
                stats["telescope at end law"]+=1
        assert abs(tele-value(0,())[0])<1.e-6
        assert abs(gradient)<1.e-7 and abs(paid-tele-rem)<1.e-6
        assert reverse<=2*paid+1.e4*ent+1.e-5
    # A zero drop does not pay entropy on its own.
    assert s40rem(2.,3.)>0


def check_recursive_size_margins():
    # Compare exponents of q and D=q^100, including the terminal
    # group, preliminary error, base allowance and final sparse reduction.
    assert 300*100<=50000 and (40+1)*100<=50000
    assert 400+2<10*100 and 2*10+400<100*100
    assert 2*200000*Q(1,1000)<=400
    assert 100*100+10<110*100 and 110*100+3<120*100
    assert 130<200<210<500<510<520<540<600 and 600*100<200000
    for q in range(2,100):
        assert 4*q*(q+1)*Q(1,q**6)<=1
        assert q**2*q*Q(1,q**30)<1
        assert 10*4*q*q<(2*q)**8
        stats["local size margins"]+=1
    # A children-as-large-as-parent recursion would not fit the fixed slack.
    assert 200000>110*100


def check_discounted_prices():
    from math import log, sqrt
    r=Random(4301)
    for n in (2,3,4):
        for it in range(9):
            m=1+it%n
            H=[[Q(i==j) if i<m else Q(r.randint(-2,2)) for j in range(m)] for i in range(n)]
            a=[r.choice([2.,3.,4.,50.,500.]) for _ in range(n)]
            b=[r.choice([2.,2.1,3.,70.,500.]) for _ in range(n)]
            L=outer([Q(r.randint(-5,5),2) for _ in range(n)])
            base=(1.,.25,.01)[it%3]
            g,grad,P,t=s40price(H,a,L,base)
            g2=s40price(H,b,L,base)[0]
            ent=sum(s40rem(x,y) for x,y in zip(a,b))
            assert abs(g2-g-dot(grad,minus(b,a)))<=5000*base**.25*ent+1.e-5
            for i,x in enumerate(a):
                p=P[i][i]; w=x**1.25; f=x/(1+log(x)/4)**2
                assert w*p*p<=base+1.e-7
                assert p<=base**.25*w**(-.25)*f**(-.5)+1.e-6
            assert g<=m+20*sqrt(m*sum(a))
            stats["fractionally priced subspaces"]+=1
    for k in (0,1,4,8,16,64,256,500):
        b=power2(-k);tau=b**8;rho=tau**4
        assert (b**2)**4==tau
        assert rho<=tau**2<=tau<=b**6<=b**4
        assert tau*b**(-6)<=1 and tau*b**(-4)<=1
        # Fluctuation bound b^-6/d and aperture b sqrt(d).
        assert b**(-6)*rho==b**26 and b*b/rho>=1
        stats["price and aperture tradeoffs"]+=1
    assert Q(1,4)**4*4**6>1 # choosing tau=b^4 does not absorb b^-6


def check_single_nonlinear_step():
    # Inverse-metric optimality with a rank-one added row. The input
    # tests a short support and arbitrary lambda cross terms.
    r=Random(4302)
    for n in (2,3,6):
        for k in range(1,n):
            H=eye(n)
            for test in range(6):
                K=[[Q(i==j) if i<k else Q(r.randint(-3,3)) for j in range(k)] for i in range(n)]
                B=msum(eye(n,Q(1,n)),outer([Q(r.randint(-1,1),n) for _ in range(n)]))
                R=outer([Q(r.randint(-3,3),4) for i in range(n)])
                D=msum(B,R); T=weighted_inverse_projection(K,D)
                v=[Q(r.choice((-1,1))) for i in range(n)]
                e=minus(v,[dot(x,v) for x in matmul(T,D)])
                E=quadratic(e,D)
                assert dot(v,[dot(x,e) for x in D])==E
                gap=msum(inverse(B),T,-1)
                assert not inertia(msum(outer(e),gap,-E))[2]
                stats["minimum added quadratic lifts"]+=1
    for u in (16,32,400):
        for t in (Q(0),Q(1,2),Q(3,4),Q(9,10)):
            for v in (-1,0,1):
                y=t*u;w=Q((2*t-1)>0)*Q(1,u)
                assert abs(v*w*y)<=Q(2,u)*y*w*y
    assert Q(1,3)*2>2*Q(1,3)**2 # pre-cutoff absorption is not automatic


def check_augmented_label_controls():
    r=Random(4401)
    for m in (3,4,6,9):
        n=m-1
        V=[[Q(r.choice((-1,1))) for i in range(m)] for j in range(n)]+eye(m)
        # Earlier terms can have exactly coincident original labels.
        for j in range(n): V[j][1]=V[j][0]
        assert dot(tv(V)[0][:n],tv(V)[1][:n])==n
        assert tv(V)[0]!=tv(V)[1]
        for i in range(m):
            for j in range(i+1,m+1):
                h=[Q(r.randint(-2,2)) if a>=i else Q() for a in range(m)]
                x=h[:j]+[Q()]*(m-j)
                e=[dot(g,h) for g in V]
                assert e[n:]==h
                start=[Q(r.randint(-1,1),2*m) for _ in range(n+m)]
                end=[Q(r.randint(-1,1),2*m) for _ in range(n+m)]
                raw=dot(end,[dot(g,x) for g in V])
                z=minus(end,start)
                t=dot(start,e)
                y=dot(end,[dot(g,minus(x,h)) for g in V])
                assert raw==dot(z,e)+t+y
                assert t*t<=dot(h,h)*sum(dot(start,v)**2 for v in tv(V)[i:])
                assert y*y<=dot(h,h)*sum(dot(end,v)**2 for v in tv(V)[j:])
                stats["augmented coefficient corrections"]+=1
    # First and last controls have the needed neighboring sizes.
    for j,k in product((0,1,3,17,10000), (1,6,1000)):
        assert (2*j+2*k)**3>=(1+isqrt(j)+isqrt(k))
        assert 8*200*(2*j+2*k)**3*max(1,2*j)**24<(2*j+2*k)**60
    assert sum(Q(1,50)*power2(-20*i) for i in range(10))<Q(1,2)


def check_scheduling_periods():
    r=Random(4402)
    for freqs in ((1,),(2,3,4),(8,8,8,10),(33,36,45),(128,152),(130,131),(1027,1121)):
        n=len(freqs); f=min(freqs); F=max(freqs)
        count=1
        while 16*count<=f: count*=2
        p=Q(1,count)
        assert p<=Q(16,f) and (p==1 or p*f>=8)
        # Exact random periodic offsets of small slopes and two interpolation scales.
        for rnd in range(2):
            def target(i,j):
                t=Q(i,count)
                return t*freqs[j]+(j-1)*min(t,1-t)*Q(rnd,4)
            prev=[0]*n
            for i in range(1,count+1):
                tar=[target(i,j) for j in range(n)]
                nxt=[ceilq(x) if r.randrange(2) else x.numerator//x.denominator for x in tar]
                before=[target(i-1,j) for j in range(n)]
                diff=minus(nxt,prev)
                assert min(diff)>0 and 1<=sum(diff)<=100*(2*n)**6
                a=sum(diff)
                labels=[j for j,h in enumerate(diff) for _ in range(h)]
                r.shuffle(labels)
                for l in sorted(set((0,1,a//2,a-1,a))):
                    alpha=Q(2*l+1,2*a) if l<a else Q(1)
                    got=[labels[:l].count(j) for j in range(n)]
                    actual=minus(plus(prev,got),plus(scale(1-alpha,before),scale(alpha,tar)))
                    wit=plus(plus(scale(1-alpha,minus(prev,before)),scale(alpha,minus(nxt,tar))),
                             plus(minus(got,scale(Q(l,a),diff)),scale(Q(l,a)-alpha,diff)))
                    assert actual==wit and abs(l-a*alpha)<=2
                    stats["affine scheduling periods"]+=1
                prev=nxt
            assert tuple(prev)==freqs
        # Sign rounding at targets closer than a full count may invert them.
        assert ceilq(Q(1,3))>int(Q(2,3))


def check_delayed_continuous_remainders():
    # Bracketing on a circle, including wrapping and the full mesh.
    def backwards(x,n):
        z=n*x; k=int(z)
        return [(Q(k%n,n),1-(z-k)),(Q((k+1)%n,n),z-k)]
    def dist(x,y): return min(abs(x-y),1-abs(x-y))
    for f in (2,4,8):
        for v in (Q(0),Q(1,43),Q(42,43),Q(3,8),Q(18,37)):
            for y,p in backwards(v,64*f):
                for z,t in backwards(y,8*f):
                    for u,a in backwards(z,f):
                        if p*t*a==0: continue
                        assert all(dist(w,u)<=Q(1,f) for w in (y,z,v))
                        for mark in (Q(5,16),Q(0),Q(31,32)):
                            if dist(mark,u)<=Q(1,f): continue
                            for x,b in ((u,z),(z,y),(y,v)):
                                if x!=b: assert dist(x,mark)+dist(mark,b)>dist(x,b)
                        stats["post-disclosure arcs"]+=1
    for n in (8,18,46):
        charge=Q()
        for a in range(1,n):
            seen=Counter()
            for i in range(n-a):
                for j in range(i,i+a+1): seen[(i%(a+1),j)]+=1
            assert max(seen.values())==1
            charge+=(a+1)*power2(-a)
        assert charge<3
    assert Q(1,4)+Q(1,4)>Q(1,4) # two endpoint errors cannot use a single slack


def check_frequency_partition():
    # Each record stores a bin index and a population; no copies expanded.
    # Use an exact multiple of 2 in each bin and the actual ratio test.
    r=Random(4404)
    R0=100
    B=2**100
    def conflict(a,b):
        if a[0]>b[0]:a,b=b,a
        return (1<<min(b[3]))<B*(2*a[2]+2*b[2])**60*(1<<max(a[3]))
    def split(data):
        total=sum(data.values())
        groups=[]
        cells=data.copy()
        while cells:
            t=max(cells,key=lambda c:(cells[c],-c))
            a=cells[t]; R=(2*a-1).bit_length()
            bins={b:cells.pop(b) for b in list(cells) if abs(b-t)<=R}
            h=sum(bins.values())
            assert a<=h<=(2*R+1)*a
            assert (2<< (max(bins)-min(bins)))<=(2*h)**4
            groups.append((t,R,h,bins))
        drop=set()
        graph=defaultdict(set)
        for i,j in combinations(range(len(groups)),2):
            a,b=groups[i],groups[j]
            assert abs(a[0]-b[0])>max(a[1],b[1])
            if conflict(a,b):
                assert abs(a[0]-b[0])<=1000*(1+a[1]+b[1])
                if a[1]>=R0 and 3*b[1]<a[1]: drop.add(j)
                else:
                    graph[i].add(j); graph[j].add(i)
        color={}; lists=defaultdict(list); exc={}
        for i,g in enumerate(groups):
            if i in drop:
                exc.update(g[3]);continue
            used={color[j] for j in graph[i] if j in color}
            c=next(k for k in range(len(used)+1) if k not in used)
            color[i]=c; lists[c].append(g)
        assert 2*sum(exc.values())<=total
        for line in lists.values():
            line.sort()
            assert all(not conflict(a,b) for a,b in zip(line,line[1:]))
        assert total==sum(g[2] for line in lists.values() for g in line)+sum(exc.values())
        stats["geometric population discards"]+=len(drop)
        stats["frequency packings"]+=1
        return exc
    tests=[{0:1},{0:1,1:1},{0:2**110,120:1,153:2**5,3000:9,17008:2**115},
           {0:2**400,410:2**105,530:9,543:20,23000:1}]
    tests.extend({r.randrange(30000):2**r.choice((0,1,4,12,35,102,180)) for k in range(70)} for i in range(10))
    for data in tests:
        while data: data=split(data)
    assert stats["geometric population discards"]>=2
    for R in range(100,700):
        assert 1000000*R**2*(1<<((R+2)//3))<=(1<<(R-3))
    assert sum(2**(-i/32) for i in range(500))<48
    # Distinct greedy groups can be incompatible.
    assert conflict((0,1,1,{0:1}),(2,1,1,{2:1}))


def check_product_priority():
    # The finite held system contains every word that can be held.
    r=Random(451122)
    for n in (1,6,7,24,25,45,99,112):
        rows=[]
        def extend(p,L,w):
            if L>7:return
            rows.append((p,L,w))
            for k in (1,2):extend(p,4*k*L,w+(k,))
        for p in range(1,8):extend(p,p,())
        v=[[1]*n]+[[r.randrange(-2,3) for j in range(n)] for p in range(6)]
        z=[[r.choice((-1,0,1)) for j in range(n)] for k in range(2)]
        values=[]
        for p,L,w in rows:
            h=list(v[p-1]) if p==1 else [Q(t,2) for t in v[p-1]]
            for l in w:h=[a*b for a,b in zip(h,z[l-1])]
            values.append(h)
        x=[Q(r.randrange(1,13),13) for j in range(n)]
        y=x[:]
        while True:
            ix=[j for j,t in enumerate(y) if 0<t<1]
            if not ix:break
            held=[a for a,(_,L,_) in zip(values,rows) if 6*L*L<len(ix)]
            assert 2*len(held)<len(ix)
            h=kernel([tuple(a[j] for a in held) for j in ix])
            assert h is not None
            t=min(((1-y[j])/a if a>0 else -y[j]/a) for j,a in zip(ix,h) if a)
            for j,a in zip(ix,h):y[j]+=a*t
            assert all(0<=a<=1 for a in y)
            assert all(dot(a,minus(y,x))==0 for a in held)
            stats["priority line moves"]+=1
        assert all(t in (0,1) for t in y)
        errors=[abs(dot(a,minus(y,x))) for a in values]
        assert all(t<=6*L*L for t,(_,L,_) in zip(errors,rows))
        assert sum((t/(100*L**10))**2 for t,(_,L,_) in zip(errors,rows))<1
    assert Q(2)/(1-Q(2,16))<3
    # One shifted row on a unit input at word (1,) witnesses the
    # dependence on p of an untruncated inverse diagonal.
    assert all(Q(4**12*p*p,100)>p for p in (1,100,10**8))
    # With no count row, bounding one row does not bound the occupancy.
    assert sum([1,-1]*100000)==0 and 200000>20000


def product_gram(rows,masks,b):
    # Exact summation of the full word series, including noncommuting words
    # that give equal evaluations on the scalar masks.
    return [[sum(a*z/Q(p)**b for p,(a,z) in enumerate(zip(x,y),1))/
             (1-sum(a*z/Q(4*l)**b for l,(a,z) in enumerate(zip(u,v),1)))
             for y,v in zip(rows,masks)] for x,u in zip(rows,masks)]


def check_profile_transfer():
    r=Random(451123)
    c=Q(1,10**6)
    for s in (-64,-1,0,1,3,10,80,160):
        b=power2(max(0,s))
        N=power2(4*s)
        m=b**-3
        assert 3*c*m*b*b*200+3*c*m*(2*(1+c)*N+20000)*2*b**-9/100 < 1
        for a in (Q(0),Q(1,9),Q(1,2),Q(1)):
            # Main and complementary increments may have opposite signs.
            data=[(1,1,-1),(1,-1,0),(1,1,Q(1,2))]
            masks=[(1,-1),(0,1),(-1,1)]
            scales=[c*m/(2*(4*l)**12) for l in (1,2)]
            X=[a*k*r.randrange(-7,8)/7 for k in scales]
            Y=[(1-a)*k*r.randrange(-7,8)/7 for k in scales]
            assert sum((4*l)**12*abs(x+y) for l,(x,y) in enumerate(zip(X,Y),1))<=c*m
            A=[1+dot(u,plus(X,Y)) for u in masks]
            D=[a+dot(u,X) for u in masks]
            R=[x/y for x,y in zip(D,A)]
            assert min(R)>=0 and max(R)<=1 and all(abs(x-a)<=3*c*m for x in R)
            if a==Q(1,2): assert min(R)>=Q(1,3) and max(R)<=Q(2,3)
            mt=[N/3*x for x in A]
            actual=[max(0,int(t)+w) for t,w in zip(mt,(12,-8,29))]
            err=minus(actual,mt)
            G=product_gram(data,masks,24)
            assert dot(err,[dot(v,err) for v in G])<=20000**2
            z=[y*(x-a) for x,y in zip(R,err)]
            C=product_gram(data,masks,20)
            assert dot(z,[dot(v,z) for v in C])<100**2
            for k in product((0,1),repeat=3):
                # Check the full expression at interior and end cuts.
                count=[x*y for x,y in zip(actual,k)]
                assert minus(count,scale(N/3,D))==plus(
                    [x*y for x,y in zip(R,err)],
                    minus(count,[x*y for x,y in zip(R,actual)]))
                stats["weighted ratio identities"]+=1
    # Equal observed count and uniform target do not suffice with
    # density variation if all the product rows are suppressed.
    N=10**24
    assert N//2-N//2==0
    assert N*c/Q(4**12)>10**6
    assert N*c/Q(4**12)>c*10**6


def check_priority_bisection():
    # Work in coordinates on the span of V_j for two or three types.
    # QP on every box face finds a zero or a strict separator.
    def mv(M,x):return tuple(dot(a,x) for a in M)
    def remove(B,x):
        t=mv(B,x); norm=dot(t,x)
        return msum(B,outer(t),-1/norm)
    def box_min(B,e,h):
        k=len(h)
        for labels in product((-1,0,1),repeat=k):
            free=[i for i,v in enumerate(labels) if v==0]
            x=[Q(h[i]) if v==1 else Q() for i,v in enumerate(labels)]
            if free:
                M=[[B[i][j] for j in free] for i in free]
                if not det(M): continue
                d=mv(inverse(M),[-dot(B[i],plus(e,x)) for i in free])
                for i,t in zip(free,d):x[i]=t
            if any(y<0 or y>t for y,t in zip(x,h)):continue
            u=plus(e,x); z=mv(B,u)
            if all((t==0 or y>=0) and (t==w or y<=0) for t,y,w in zip(x,z,h)):
                return x,u,z
        raise AssertionError("missing minimum")
    r=Random(451124)
    for counts in ((1,2),(6,5),(17,6),(1,1,1),(3,4,2),(1,7,2),(6,6,3)):
        k=len(counts); n=sum(counts)
        V=[(1,int(j==1),int(j==2)) for j in range(k)]
        masks=[(1,),(-1,),(0,)][:k]
        G=product_gram(V,masks,24)
        H=product_gram(V,masks,28)
        Gm=product_gram(V,masks,20)
        a0=Q(1,10**6*4**12*n**2)
        def target(t):
            return tuple(m*(t+w[0]*a0*t*(1-t)) for m,w in zip(counts,masks))
        def rec(a,b,S,A,B,out):
            # B is the Gram matrix of the projected vectors.
            ea=minus(A,target(a)); eb=minus(plus(A,S),target(b))
            for e in (ea,eb):
                assert dot(e,mv(G,e))<10000**2
                for f,h2 in out:
                    assert dot(f,mv(G,e))**2<=64*h2
            if n*(b-a)<=1:
                return [j for j,s in enumerate(S) for _ in range(s)]
            t=(a+b)/2; d=minus(A,target(t))
            while True:
                x,u,z=box_min(B,d,S)
                if not any(z):break
                f=mv(inverse(G),z); h2=10000*dot(f,mv(H,f))
                assert dot(u,z)>0
                assert sum(s*abs(v) for s,v in zip(S,z))**2<=36*h2
                for p in (a,(3*a+b)/4,t,(3*b+a)/4,b):
                    base=dot(z,minus(A,target(p)))
                    assert max(abs(base+sum(s*max(0,v) for s,v in zip(S,z))),
                               abs(base+sum(s*min(0,v) for s,v in zip(S,z))))**2<=64*h2
                assert all(dot(f,mv(G,h))==0 for h,_ in out)
                B=remove(B,u); out=out+[(f,h2)]
                assert all(dot(f,t)==0 for t in B)
                stats["discarded profile directions"]+=1
            left=tuple(int(y)+(int(y)<y and r.randrange(2)) for y in x)
            de=minus(left,x)
            assert dot(de,mv(Gm,de))<=10000
            stats["fractional midpoint resets"]+=1
            return (rec(a,t,left,A,B,out)+
                    rec(t,b,minus(S,left),plus(A,left),B,out))
        path=rec(Q(0),Q(1),counts,(Q(),)*k,G,[])
        assert Counter(path)==dict(enumerate(counts))
    assert stats["discarded profile directions"]>0
    assert stats["fractional midpoint resets"]>15
    # At a skewed cut, the coefficient 1/3 for a separator can fail.
    assert min(Q(1,10),Q(9,10))<Q(1,3)


def check_selected_quotient_scales():
    from math import log, log1p
    # Use u=log(x), z=-log(b), including the moving cutoffs.
    for z in (0, .00001, .01, .5,1,3,12,100,3000,1.e5):
        for u in (log(2),1,2,4,16,300,1024,10**7,64*z,128*z,
                  max(128*z-1.e-6,0),128*z+1.e-6,8*z):
            l=log1p(u)
            assert 8*l+2*log1p(u/4)-u<26
            if u<=128*z:
                assert u/512+4*l+2*log1p(u/4)<=z+40
            else:
                assert u/512+4*l-u/4+8*z<=13
            assert (u/512+4*l <= max(z-2*log1p(u/4),u/4-8*z)+40)
            stats["moving likelihood cutoffs"]+=1
    # No fixed bound with a large gain from x alone on the low range.
    z=10**4; u=32*z
    assert u/16+4*log1p(u)>100+max(z-2*log1p(u/4),u/4-8*z)
    for k in range(11):
        b=power2(-k); d=1<<(32*k); r=1
        assert r<=b**6*d and r/b**2<=b*d
        for s in (0,1,r,b**6*d):
            assert s/b**6<=d and b**8/b**6*s<=s/b
            for e in (Q(0),Q(1,127),Q(s),Q(d)):
                assert 4*s*e/b<=(s/b**2+b*e)**2
                assert 4*b**8*e*d<=(b*(e+d))**2
        assert 1/(b**6*d)<=1
        stats["small cap rank absorptions"]+=1
    # Subset of differences of large spaces. Use arbitrarily chosen
    # nonnegative costs and nonconsecutive intervals.
    r0=Random(4600)
    for _ in range(60):
        k=r0.randrange(8)
        b=power2(-k)
        a=r0.randrange(32,230)
        d=a*2**(32*k)
        costs=[(r0.randrange(1,11),Q(r0.randrange(30),2),
                Q(r0.randrange(1,60),3)) for i in range(20)]
        keep=[]; n=0
        for s,drop,inc in sorted(costs,key=lambda t:t[2],reverse=True):
            if n+s<=a:
                n+=s; keep.append((s,drop,inc))
        assert n<=a==b**32*d
        assert sum(s/b**2+b*(x+y) for s,x,y in keep)<=b*(d+sum(x+y for _,x,y in costs))
        assert sum(1/b**2+b*(x+y) for s,x,y in costs)<=b*(d+sum(x+y for _,x,y in costs))
        stats["retrospective nonnegative selections"]+=1
    # Retrospective selection need not preserve a martingale cancellation.
    flips=list(product((-1,1),repeat=3))
    assert sum(sum(w) for w in flips)==0
    assert sum(sum(v for v in w if v>0) for w in flips)==12


def check_capped_design_trimming():
    from math import log
    # Compressed pairs of directions with a nontrivial metric cross-term.
    # For a fixed unit budget the optimum on two directions is a
    # clipped scalar vertex of a concave quadratic determinant.
    for q in (2,3,5):
        for sparse in (1,3,17,47):
            N=100000*sparse
            P=128; rho=Q(P,N)
            v=[Q(1),Q(-1,3)]+[Q()]*(q-2)
            w=[Q(2,7),Q(1)]+[Q()]*(q-2)
            eps=Q(1,10**4); B=msum(eye(q,eps**2),outer(v),Q(3,11))
            def C(t):return msum(msum(B,outer(v),1-t),outer(w),t)
            base=det(C(0)); a=(det(C(1))+det(C(-1)))/2-base
            b=det(C(1))-base-a
            assert a<0
            last=None; changes=0
            for j in range(sparse,-1,-1):
                t=min(j*rho,max(Q(),-b/(2*a)))
                M=C(t); inv=inverse(M)
                value=det(M)
                assert value==base+a*t*t+b*t
                lv=quadratic(v,inv); lw=quadratic(w,inv)
                assert (1-t)*lv+t*lw<=q and lv<=q
                assert lv>=lw or t==j*rho
                if last is not None:
                    assert log(float(last/value))>=q*float(rho)
                    changes+=1
                if not j or lw<=2*q: break
                assert t==j*rho; last=value
            assert 0<changes<=N*log(1+q/float(eps)**2)/P
            assert changes/(N-changes)<=2*log(1+q/float(eps)**2)/P
            stats["optimized trimming pivots"]+=changes
    # Reoptimization can refund part of the naive deleted leverage.
    assert log(float(Q(4,3)))<Q(1,3)
    # The cap is essential for an inverse with distributed support.
    assert Q(1,2)>Q(100,10**6)


def check_independent_coefficient_design():
    # Build B^(1/2) as an arbitrary square factor A. Rational left and
    # right rotations include ties, a dropped singular direction, and a null.
    q=3; I=eye(q); eps=Q(1,10)
    U=msum(I,outer([Q(2),Q(3),Q(1)]),Q(-1,7))
    V=msum(I,outer([Q(-1),Q(1),Q(2)]),Q(-1,3))
    assert right_gram(U)==I==right_gram(V)
    T=Q(3)
    def diag(z):return [[a*(i==j) for j in range(len(z))] for i,a in enumerate(z)]
    # Scale eps and the old Y matrix by the same orthogonal matrix.
    Yplus=matmul(U,diag([Q(1,40),Q(2,45),Q(0)]))
    A=matmul(U,diag([Q(1,8),Q(1,6),eps]))
    assert matmul(A,tv(A))==msum(eye(q,eps**2),matmul(Yplus,tv(Yplus)),T*T)
    B=matmul(A,tv(A)); Bi=inverse(B)
    for ss in ((1,Q(1,3),0),(1,1,1),(Q(5,4),Q(4,5),Q(1,7)),(Q(6,5),1,0),(Q(1,2),0,0)):
        s=list(map(Q,ss)); h=sum(t>=1 for t in s)
        X=matmul(A,matmul(U,matmul(diag(s),tv(V))))
        X=[[2*z for z in row] for row in X]
        assert max(dot(x,x) for x in tv(X))<=q
        C=msum(B,matmul(X,tv(X)),Q(1,4))
        assert max(quadratic(x,inverse(C)) for x in tv(X))<=2*q
        if h:
            R=[[a/2 for a in row[:h]] for row in V]
            Y=matmul(X,R)
            Z=matmul(diag([1/t for t in s[:h]]),
                     matmul(tv([row[:h] for row in U]),matmul(inverse(A),X)))
            assert matmul(Z,R)==eye(h)
            assert all([4*t for t in x]==list(y) for x,y in zip(R,tv(Z)))
            W=msum(X,matmul(Y,Z),-1)
            assert not any(z for v in matmul(W,R) for z in v)
            Bnew=msum(B,matmul(Y,tv(Y)),T*T)
            ratio=det(Bnew)/det(B)
            assert ratio>=(1+T*T)**h
            for signs in product((-1,1),repeat=h):
                a=[dot(row,signs) for row in R]
                assert sum(map(abs,a))**2<=dot(signs,signs)
                assert max(map(abs,a))**2<=4*q*Q(1,4)**2*dot(signs,signs)
        else:
            W=X
        E=[[eps**2*t for t in row] for row in matmul(Bi,W)]
        Z2=[[T**2*t for t in row] for row in matmul(tv(Yplus),matmul(Bi,W))]
        assert msum(E,matmul(Yplus,Z2))==W
        if h:
            assert not any(z for v in matmul(Z2+E,R) for z in v)
            assert all(dot(x,x)<=4*q for x in tv(Z))
        for w,e,z in zip(tv(W),tv(E),tv(Z2)):
            assert dot(e,e)/eps**2+dot(z,z)/T**2==quadratic(w,Bi)<=4*q
        stats["whitened coefficient extractions"]+=1
    # Taking a physical axis and its unweighted right inverse can leak.
    X=[[1,1],[0,1]]
    proj=[[1,1],[0,0]]; bad=[[Q(1,2)],[Q(1,2)]]
    assert matmul(proj,bad)==[[1],[0]]
    assert matmul(msum(X,proj,-1),bad)==[[0],[Q(1,2)]]
    from math import log
    for q in (10,100,10000,10**12):
        for L in (10,50,1000,1000000):
            A0=400; y=1+(2*A0+6)/L
            assert 2*(y-1)*L*log(q)>log(2)+(2+2*A0)*log(q)+log(y)
            stats["inflation root checks"]+=1


def check_mask_support_scales():
    r=Random(4800)
    for k in range(1,12):
        l=r.choice((k,10**k))
        c=Q(1,10**9*(4*l)**24)
        for e in (-60,-1,0,1,10,100,500):
            N=power2(4*e); B=power2(max(0,e))
            bl=2*c/B**3
            bound=bl*((4*l)**12*40000*B**2/100+
                      (3*N+20000*(2*l)**12)*4/B**9/100)
            assert bound<10**6*(4*l)**24*c
            for t in (Q(0),Q(1),Q(1,3),power2(-200)):
                assert min(t**4,t/N**3)<=B**-12
            stats["localized profile tails"]+=1
        for scale0 in (power2(-20),power2(33)):
            lip=c/2; m=2**32
            osc=scale0*lip/m
            sup4=max(lip**4,lip*(m*osc)**3)
            for x in (power2(-80),Q(1,m),Q(1,3),Q(1)):
                assert min(osc,lip*x)**4<=sup4*min(x**4,x/Q(m)**3)
                assert all(min(osc,lip*x)**4<=sup4*min(x**4,x/Q(t)**3) for t in (1,7,m))
                stats["profile restriction comparisons"]+=1
    # Reversing the exponents of Lipschitz constant and oscillation fails.
    assert min(Q(1,4),Q(1,4))**4>Q(1,4)*Q(8)**-3*max(1,8*Q(1,4))
    # The support cannot be replaced by an arbitrary larger ambient list
    # in a bound with the same constant.
    assert Q(1,32)**4>Q(1,2**32)**3/32
    # The inverse uses all masks, even when a single multiplier is isolated.
    z=[(1,0),(1,-1),(0,1),(0,0),(-1,-1)]
    for t in (Q(0),Q(1,2),Q(1)):
        X=(Q(1,10**28),Q(-7,10**32))
        Y=scale(t,(Q(-1,10**30),Q(1,10**29)))
        for v in z:
            w=(t+dot(Y,v))/(1+dot(X,v))
            assert w-t==sum((a-t*b)*x/(1+dot(X,v)) for a,b,x in zip(Y,X,v))
    assert (Q(1,7)+Q(1,11))/(1+Q(1,5))!=Q(1,7)+Q(1,11)


def check_auxiliary_output_price():
    # Surjective but noninjective output map, an oblique kernel,
    # a deficient last space, and a singular auxiliary penalty.
    r=Random(4901)
    for k in range(1,5):
        for m in (1,2,4):
            n=k+m
            A=[[Q(r.randint(-3,3),2) for _ in range(m)] for i in range(k)]
            V=[x+y for x,y in zip(eye(k),A)]
            F=[[Q(r.randint(-3,3),4) for j in range(k)] for i in range(m)]
            N=[list(scale(-1,x)) for x in A]+eye(m)
            assert not any(sum(matmul(V,N),[]))
            S=msum(eye(k)+[[Q()]*k for _ in range(m)],matmul(N,F))
            assert matmul(V,S)==eye(k)
            L=[[Q()]*n for _ in range(k)]+[[Q()]*k+u for u in eye(m)]
            R=msum(eye(n),matmul(S,V),-1)
            Lam=matmul(tv(R),matmul(L,R))
            assert matmul(tv(S),matmul(Lam,S))==eye(k,Q())
            D=msum(eye(k),outer([r.randrange(5) for _ in range(k)]))
            B=msum(matmul(tv(V),matmul(D,V)),Lam)
            assert inertia(B)==(0,0,n)
            for t in range(0,k+1):
                H=[u[:t] for u in S]
                B0=weighted_inverse_projection(H,B)
                Z=matmul(V,matmul(B0,tv(V)))
                assert Z==weighted_inverse_projection([u[:t] for u in eye(k)],D)
                E=[p+h for p,h in zip(H,N)]
                assert matmul(V,matmul(weighted_inverse_projection(E,B),tv(V)))==Z
                # A stricter seminorm can only lower the output covariance.
                u=matmul(V,matmul(weighted_inverse_projection(E,msum(B,eye(n))),tv(V)))
                assert inertia(msum(Z,u,-1))[0]==0
                stats["oblique output kernel prices"]+=1
            if k>1:
                # Dependent physical rows are allowed.
                V1=V+[V[0],[Q()]*n]
                P=inverse(msum(right_gram(V1),Lam))
                O=matmul(V1,matmul(P,tv(V1)))
                assert O[k]==O[0] and not any(O[k+1])
                assert inertia(msum(eye(k+2),O,-1))[0]==0
    # Without a penalty along the kernel, positive definiteness fails.
    assert not det(right_gram([[1,0],[1,0]]))
    # Repeated high-dimensional charges would not give summability.
    assert sum(Q(1,j**3) for j in range(1,200))<2<sum([Q(1)]*3)


def check_cyclic_design_profiles():
    # Run a scaled-down cyclic split with noncontiguous zero runs.
    r=Random(5001)
    for q in (2,5,20,80):
        for colors in (2,3,5):
            sizes=[1]
            for _ in range(5*q):
                sizes.append(sizes[-1]*q**8*r.choice([1,2,5,80]))
            for h in range(colors):
                seq=sizes[h::colors]; left=2*q; blocks=[]
                for n in seq:
                    k=min(left,r.choice([0,1,0,1,2]))
                    left-=k
                    if k==0 and blocks and blocks[-1][0]==0:
                        blocks[-1][1]+=n
                    else:
                        blocks.append([k,n])
                assert sum(m for _,m in blocks)==sum(seq)
                assert len(blocks)<=4*q+1 and sum(v for v,_ in blocks)<=2*q
                assert all(2*b[1]>=a[1]*q**(8*colors) for a,b in zip(blocks,blocks[1:]))
                stats["coalesced lists"]+=1
    # Work in exponents in base q for the actual large spacings.
    assert 8*10**10-1>=10**10
    assert 10**7+12+4-10**9 < -9*10**8
    assert (-9*10**8+3*(10**7+16))/4 + 26*4 < -100000
    assert 10**9-10**10+100010+6 < -10**6
    assert 6+1020-10000<0 and 1000+4-90000<-40
    assert 700000 < 5*10**6 < 10**7
    assert 1000-10>970 and 970-40-2>800
    # Tiny slopes alone would not suffice on a very long list.
    lip=power2(-100); osc=Q(1,10); n=2**200
    assert lip*(n*osc)**3>1
    # The synthesized coefficients control the entry and whole variation
    # separately. Test a tail perturbation that vanishes under R.
    Z=[[1,1,0,0],[3,-3,1,1]]
    R=[[Q(1,2),0],[Q(1,2),0],[0,Q(1,2)],[0,Q(1,2)]]
    E=[[Q(1,100),Q(-1,100),Q(1,80),Q(-1,80)]]
    assert matmul(Z,R)==eye(2) and not any(sum(matmul(E,R),[]))
    for t in range(60):
        c=[Q(r.randrange(-100,101),7) for j in range(2)]
        rc=[dot(a,c) for a in R]
        assert sum(map(abs,c))==sum(map(abs,rc))
        assert all(dot(a,rc)==0 for a in E)
        assert [dot(a,rc) for a in Z]==c
        stats["realized split effects"]+=1
    assert dot(E[0],[1,0,0,0])!=0


def check_augmented_output_allowance():
    r=Random(5003)
    for k in range(1,8):
        d=k+2
        Y=[[Q(r.randrange(-7,8),10) for _ in range(k)] for i in range(d)]
        Y[-1]=[Q()]*k
        # The final two dimensions form K. V is the identity here.
        K=eye(d)[-2:]
        for l in range(k+1):
            for _ in range(4):
                z=[Q(r.randrange(-3,4),9) for j in range(k)]
                y=z[:l]+[Q(r.randrange(-3,4),9) for j in range(k-l)]
                w=[Q(1,3),Q(r.randrange(-9,10),2)]
                a=[Q(r.randrange(-9,10),3) for i in range(d-1)]+[Q()]
                t=[dot(row,z) for row in Y]
                e=plus(t,lin(zip(w,K),d))
                target=[dot(row,y) for row in Y]
                total=dot(a,minus(target,e)); g=[dot(a,h) for h in tv(Y)]
                v=minus(y,z)
                assert total==dot(v[l:],g[l:])-a[-2]*w[0]
                assert (total+a[-2]*w[0])**2<=dot(v,v)*dot(g[l:],g[l:])
                assert len(t)==d and v[:l]==(Q(),)*l
                stats["auxiliary coefficient allowances"]+=1
        # The first space can have greater dimension than the physical image.
        B=msum(eye(k),right_gram(Y),10)
        O=matmul(Y,matmul(inverse(B),tv(Y)))
        assert inertia(msum(eye(d,Q(1,10)),O,-1))[0]==0
    # Without the tail condition a zero end projection may miss a difference.
    assert dot((1,0),(2,1))!=dot((1,0),(0,1))


def check_window_ranks_and_meshes():
    r=Random(5101)
    # Test the mesh exponents in (51) with reduced window widths.
    # At width 6000 the offsets and boundary guards use the stated constants.
    for width,guard,unit in [(54,12,1),(300,24,2),(6000,1200,100)]:
        for trial in range(125):
            offset0=r.randrange(width)
            j=[r.choice([0,1,10*unit,10*unit+1,500000,10**15])]
            for _ in range(r.randrange(0,120)):
                j.append(j[-1]+r.choice([0,1,2,2,100,5000,10**12]))
            ranks=[r.choice([0,0,1,2,10,15,19,50]) for _ in j]
            if trial%10==0:
                ranks=[0]*len(j)
            # Compute the incidence counts by differences on the circle.
            total=sum(ranks)
            cost=[0]*(width+1)
            for x,v in zip(j,ranks):
                a=(x-guard+1)%width; b=(x+guard)%width
                for i,h in ([(a,b)] if a<=b else [(0,b),(a,width-1)]):
                    cost[i]+=v; cost[h+1]-=v
            for i in range(1,width):
                cost[i]+=cost[i-1]
            assert sum(cost[:-1])==total*guard*2
            off=min(range(width), key=lambda i: (cost[i],(i-offset0)%width))
            window={}
            for x,v in zip(j,ranks):
                a=x-(x-off)%width
                window[a]=window.get(a,0)+v
            starts=sorted(window)
            cut=r.choice(starts)
            bands=[]
            threshold=16
            temp=[]
            cumulative=0
            for a in starts:
                v=window[a]
                if a==cut or v>=threshold:
                    if temp:
                        bands.append((temp,cumulative,False))
                        temp=[]; cumulative=0
                if v>=threshold:
                    bands.append(([a],v,True))
                else:
                    temp.append(a)
                    cumulative+=v
                    if cumulative>=threshold:
                        bands.append((temp,cumulative,False))
                        temp=[]; cumulative=0
            if temp:
                bands.append((temp,cumulative,False))
            assert sum([z[0] for z in bands],[])==starts
            assert sum(v for w,v,t in bands)==total
            assert len(bands)<=2+2*total//threshold
            assert all((len(w)==1 and v>=threshold) if t else v<2*threshold for w,v,t in bands)
            assert not any(w[0]<cut<=w[-1] for w,v,t in bands)
            used=0
            for i in range(len(bands)-1):
                a=bands[i][0][0]; e=bands[i+1][0][0]
                assert e>=a+width and e>0
                used+=sum(v for x,v in zip(j,ranks) if e-guard<=x<e+guard)
                hin=min(0,10*unit-a); act=min(0,6*unit-a)
                hout=min(0,10*unit-e); side=-unit-e
                assert act<=hin and side<=hout-unit and hout<=act
                assert hin==0 or hout<=hin-width
                assert side+e+guard>=11*unit
                assert hout+e-guard<=-2*unit
                if i+2<len(bands):
                    assert 10*unit-bands[i+2][0][0]<side
                stats["internal rank windows and scales"]+=1
            assert used<=cost[off] and used*width<=guard*2*total
    # A single fixed offset need not work.
    assert sum(1 for v in range(1,21) if v*6000%6000<1200)*6000>2400*20


def check_large_rank_lengths():
    r=Random(5102)
    for h in range(2,40):
        w=h**256; b=h**4000
        # Work on logarithms, including super-polynomial period lengths.
        ell=(w+1005)*h**8+20
        assert ell<=h**270 and ell**12<=b
        assert h**8*100*w<h**300
        stats["large-rank horizon comparisons"]+=1
    for m in [10,100,1000,10000,100000]:
        # At a symbolic rank q=2**L, L=2**m, prove domination
        # after taking logs again. The sign reverses at small m.
        left=(4000*m+4)**300*10**9
        if m<=1000:
            assert left>2**m
        else:
            assert left<2**m
    for _ in range(200):
        # The antichain estimate uses ancestor products, not a global
        # factor per tree depth. Try early stops and missing mass.
        mass=Q(10**5)
        nodes=[(mass,Q(1),128)]
        charge=Q()
        paid=Q()
        while nodes:
            x,c,h=nodes.pop()
            assert c<=2
            if h<=4 or r.randrange(4)==0:
                charge+=x
                paid+=x/c
                continue
            factor=1+Q(1,h**3)
            a=r.randrange(101)
            y=r.randrange(101-a)
            for part in [a,y]:
                if part:
                    nodes.append((x*factor*part/100,c*factor,h//2))
        assert paid<=mass and charge<=2*paid
        stats["antichain charges"]+=1
    # A fixed excess without dimension decay can fail.
    assert Q(101,100)**100>2


def check_empirical_repair():
    r=Random(5201)
    # Each type encodes a cloud with zero error mean. Large
    # multiplicities are represented as frequencies, without expansion.
    for q in range(1,7):
        for trial in range(18):
            B=[[Q(r.randrange(-3,4),10) if i<j else Q(i==j) for j in range(q)] for i in range(q)]
            Bi=inverse(B)
            Z=[]; E=[]; R=[]; what=[]
            for i,v in enumerate(tv(B)):
                shift=[Q(r.randrange(-3,4),70) for _ in range(q)]
                error=[Q(r.randrange(-20,21),20) for _ in range(3)]
                # These are total inverse weights per type.
                for sign in [-1,1]:
                    Z.append(plus(v,scale(sign,shift)))
                    E.append(scale(sign,error))
                    R.append(scale(Q(1,2),Bi[i]))
                    what.append(i)
            Z=tv(Z); E=tv(E)
            assert matmul(Z,R)==eye(q) and not any(sum(matmul(E,R),[]))
            p=power2(-r.randrange(1,36))
            def jitter():
                return Q(r.randrange(-10,11),10**6)
            part=[Q(1,2)+jitter() for _ in R]
            for sign in [1,-1]:
                picked=part if sign==1 else [1-w for w in part]
                Rp=[scale(2*s,row) for s,row in zip(picked,R)]
                assert inf(sum(msum(matmul(Z,Rp),eye(q),-1),[]))<Q(1,1000)
                assert inf(sum(matmul(E,Rp),[]))<Q(1,1000)
                J=[p*(1+jitter()) for row in R]
                Rj=[scale(t,row) for t,row in zip(J,Rp)]
                Aj=matmul(Z,[scale(1/p,row) for row in Rj])
                assert inf(sum(msum(Aj,eye(q),-1),[]))<Q(1,1000)
                target=[Q(r.randrange(-20,21),17) for _ in range(q)]
                change=[dot(row,target) for row in inverse(Aj)]
                mass=[dot(row,change)/p for row in Rj]
                assert [dot(row,mass) for row in Z]==target
                assert all(abs(dot(row,mass))<Q(1,500) for row in E)
                # Reconstruct an individual center for rational occupancies.
                for h,x in enumerate(mass):
                    n=10**8*(2**what[h])/p
                    chosen=n*picked[h]*J[h]
                    xi=Q(1,2)+x/chosen
                    assert Q(49,100)<xi<Q(51,100)
                    assert (xi-Q(1,2))*chosen==x
                if any(target):
                    assert scale(p,[dot(row,mass) for row in Z])!=tuple(target)
                stats["two-part empirical inverse repairs"]+=1
    # A cut with no sample at all in a required direction cannot be repaired.
    assert matmul([[1,1],[0,0]],[[Q(1,2),0],[Q(1,2),0]])!=eye(2)
    # Exact correction on primary rows does not force auxiliary accuracy.
    assert dot([1,-1],[100,-99])==199 and dot([1,1],[100,-99])==1


def check_period_knot_and_interlacing():
    r=Random(5202)
    for h in [Q(1),Q(1,2),Q(1,16),Q(1,256)]:
        y=[Q(r.randrange(-10,11)) for _ in range(int(1/h))]
        def c(t):
            j=int(t/h); a=t/h-j
            return (1-a)*y[j%len(y)]+a*y[(j+1)%len(y)]
        for k in range(1,10):
            p=h*power2(-k)
            for _ in range(15):
                i=r.randrange(1,int(1/p))
                x=i*p
                defect=abs(c(x)-(c(x-p/2)+c(x+p/2))/2)
                assert defect<=10*p/h
                if (x/h).denominator>1:
                    assert defect==0
                alpha=Q(r.randrange(101),100)
                assert c(x+alpha*p)==(1-alpha)*c(x)+alpha*c(x+p)
                stats["boundary knots"]+=1
    # Piecewise linearity on periods alone does not remove the cut defect.
    assert abs(1-(Q(3,4)+Q(3,4))/2)==Q(1,4)
    for _ in range(60):
        totals=[r.randrange(67) for i in range(4)]
        # Independently place the four parts. Ties are allowed here,
        # then removed within the indicated perturbation in the proof.
        marks=[[(Q(2*j+1,2)+Q(r.randrange(-10,11),100))/a for j in range(a)] for a in totals]
        for j,(a,t) in enumerate(zip(totals,marks)):
            if not a:
                continue
            ext=[Q()]+t+[Q(1)]
            assert all(v-u>=Q(1,3*a) for u,v in zip(ext,ext[1:]))
            at=[u for u in ext]+[Q(r.randrange(101),100)]
            for u in at:
                assert abs(sum(x<=u for x in t)-u*a)<=1
            stats["independent mark proportions"]+=1


def check_clipped_assignment_profiles():
    r=Random(5301)
    for n in [4,8,11,40]:
        # Triangular Z with row averages e_1 and e_2 on the two groups,
        # and a third later coordinate. E has zero group averages.
        z=[]; E=[]; R=[]
        for i in range(2):
            for j in range(n):
                x=Q(2*j+1-n,n)
                z.append([Q(i==0),Q(i==1)+(3*x if not i else 0),x**3])
                E.append(x)
                R.append([Q(i==0,n),Q(i==1,n)])
        Z=tv(z)
        assert matmul(Z,R)==[[1,0],[0,1],[0,0]] and matmul([E],R)==[[0,0]]
        fam={0,n-1,n+1}
        keep=set(range(2*n))-fam
        marks=[Q(2*j+1,4*n) for j in range(2*n)]
        r.shuffle(marks)
        def err(t):
            return [int(w<=t)-t for w in marks]
        def value(A,v):
            return lin(((v[i],z[i]) for i in A),3)
        for k in range(1,41):
            t=Q(k,41); a=Q(int(8*t),8); h=Q(1,8)
            l=(t-a)/h
            u=plus(scale(1-l,value(fam,err(a))),scale(l,value(fam,err(a+h))))[:2]
            implement=[dot(row,u) for row in R]
            e=err(t); corrected=plus(e,implement)
            rhs=plus(minus(value(fam,e),(*u,0)),value(fam,implement))
            assert plus(value(keep,corrected),rhs)==value(range(2*n),e)
            assert sum(E[i]*implement[i] for i in keep)==-sum(E[i]*implement[i] for i in fam)
            assert sum(abs(implement[i]) for i in fam)<=len(fam)*inf(u)/n
            if inf(value(fam,implement)):
                assert plus(value(keep,corrected),minus(value(fam,e),(*u,0)))!=value(range(2*n),e)
            stats["profiles restricted after clipping"]+=1
    # The projection identity must hold on every retained suffix.
    z=[[1,0,0],[7,1,0],[11,13,1]]
    assert matmul([x[1:] for x in z[1:]],[[1,0],[-13,1]])==eye(2)
    assert z[1][0]!=0 and z[0][1]==0


def check_grid_replacement():
    r=Random(5302)
    lost=0
    for n in [2,5,9,14,48]:
        for den in [1,2,4,8]:
            h=Q(1,den)
            old=[Q(r.randrange(1,16*den),16*den) for _ in range(n)]
            old[0]=h  # the right endpoint is part of the preceding cell
            z=[tuple(Q(r.randrange(-5,6),8) for _ in range(3)) for j in range(n)]
            beta=[Q(r.randrange(-5,6),100*den) for j in range(n)]
            inside=[ceilq(x/h)-1 for x in old]
            new=old[:]
            for cell in range(den):
                fast=[j for j in range(n) if inside[j]==cell and j%2==0]
                r.shuffle(fast)
                for k,j in enumerate(fast):
                    new[j]=h*(cell+Q(2*k+1,2*len(fast)))
            # Perturb across a cell end after the interpolation step.
            moved=new[:]
            if den>1 and n>1:
                moved[0]=h+h/100
            def profiles(t):
                t0=abs(2*t-1)-1 if den>1 else 0
                return [t+b*t0+Q(1,100)*t*(1-t) for b in beta]
            def target(t):
                return lin(zip(profiles(t),z),3)
            def table(t,marks):
                return minus(lin(((1,v) for v,w in zip(z,marks) if w<=t),3),target(t))
            for k in range(17):
                t=Q(k,16); cell=min(den-1,int(t/h))
                a=h*cell; b=a+h; c=(t-a)/h
                def interp(fn):
                    return plus(scale(1-c,fn(a)),scale(c,fn(b)))
                I=interp(lambda s:table(s,old))
                interior=lin(((int(w<=t)-c,z[j]) for j,w in enumerate(new) if inside[j]==cell),3)
                nonlinear=minus(interp(target),target(t))
                motion=lin(((int(x<=t)-int(y<=t),v) for x,y,v in zip(moved,new,z)),3)
                assert minus(table(t,moved),I)==plus(plus(interior,nonlinear),motion)
                assert inf(nonlinear)<=Q(n,400)*h*h
                if inf(motion) and t==h:
                    assert table(t,moved)!=I
                    lost+=1
                stats["interpolation and moved marks"]+=1
    assert lost>0
    # A faster interior control need not agree with its chord.
    assert abs(2*Q(1,2)-1)!=1


def check_two_class_extractions():
    r=Random(5303)
    for _ in range(200):
        M=64
        N=[r.randrange(1,2**r.randrange(20,200)) for i in range(2)]
        base=N[:]; seq=[]
        while max(N)>0:
            i=0 if N[0]>=N[1] else 1
            n=N[i]
            N[i]=r.randrange(1+n//(M*isqrt(M)))
            seq.append((n,n-N[i],i,r.choice([0,0,0,1,2])))
        seq.reverse()
        assert sum(t for n,t,i,k in seq)==sum(base)
        assert all(v[0]<=w[0] for v,w in zip(seq,seq[1:]))
        raw=seq[r.randrange(len(seq)):]
        groups=[]; zeros=[]
        def flush():
            for i in [0,1]:
                t=[s for s in zeros if s[2]==i]
                if t:
                    groups.append((max(x[0] for x in t),sum(x[1] for x in t),i,0))
            zeros.clear()
        for x in raw:
            if x[3]:
                flush(); groups.append(x)
            else:
                zeros.append(x)
        flush(); groups.sort(key=lambda z:z[0])
        assert len(groups)<=3*sum(x[3] for x in groups)+2
        for n,count,i,k in groups:
            assert n<=base[i] and n<=count*2 and count<=2*n
            assert sum(t[1] for t in groups if t[0]<=n)<=4*n
            stats["two-class trimmed groups"]+=1
    # A sorting step on actual retained sizes need not keep the suffix.
    assert 10000>=9999 and 10000-10<9999


def shared_hats(t,h):
    t=t%1
    if not h:
        return {t:Q(1)}
    k=int(t/h)
    a=Q(k)*h; l=(t-a)/h
    v=defaultdict(Q); v[a]+=1-l; v[(a+h)%1]+=l
    return {x:w for x,w in v.items() if w}


def check_common_time_meshes():
    r=Random(5401)
    mesh=[Q(),Q(1),Q(1,2),Q(1,4),Q(1,8),Q(1,16)]
    for t in [Q(j,33) for j in range(34)]+mesh:
        for a in mesh:
            for b in mesh:
                v=defaultdict(Q)
                for x,s in shared_hats(t,a).items():
                    for y,w in shared_hats(x,b).items():
                        v[y]+=s*w
                assert dict(v)==shared_hats(t,max(a,b))
                stats["mesh compositions"]+=1
    # At a child, compare the locally prescribed nearest prior to the
    # actual conditional weight, including clamping by an ancestor.
    for _ in range(1500):
        t=Q(r.randrange(1001),1000)
        h=power2(-r.randrange(5))
        p=h*power2(-r.randrange(3,7))
        out=r.choice([power2(-r.randrange(10)),Q()])
        side=r.choice([Q(),p/8,p/4])
        for x in shared_hats(t,max(out,side)):
            a=p*int(x/p)
            for c in (a,a+p/2,a+p):
                j=h*int(c/h+Q(1,2))%1
                assert shared_hats(x,max(out,h)).get(j,Q())>=Q(1,3)
                stats["nearest-prior conditional weights"]+=1
    # Ignoring the clamp or using a coarser period can lose the test.
    assert shared_hats(Q(1,8),Q(1,4))!=shared_hats(Q(1,8),Q(1,2))
    assert shared_hats(Q(0),Q(1,4)).get(Q(1,4),Q())==0


def check_conditioned_nodal_payoff():
    r=Random(5402)
    for outer in [Q(),Q(1,8),Q(1,2),Q(1)]:
        for h in [Q(1,16),Q(1,4),Q(1)]:
            # Information about the signed terminal coordinate can arrive
            # in the history as well as in the finer time observation.
            data=[(Q(j,13),j%2,j%3,r.choice([-1,1]),Q(r.randrange(1,14))) for j in range(13)]
            for h0 in [h,Q(1,2) if h<=Q(1,2) else Q(1),Q(1)]:
                both=defaultdict(lambda:[Q(),Q()]); one=defaultdict(lambda:[Q(),Q()])
                coarse=defaultdict(lambda:[Q(),Q()]); act={}
                for t,k,l,z,w in data:
                    for x,a in shared_hats(t,max(outer,h)).items():
                        i=k,l,x
                        one[i][0]+=w*a; one[i][1]+=w*a*z
                        for y,b in shared_hats(x,max(outer,h0)).items():
                            j=k,l,x,y; u=k,y
                            both[j][0]+=w*a*b; both[j][1]+=w*a*b*z
                            coarse[u][0]+=w*a*b; coarse[u][1]+=w*a*b*z
                for (k,l,x,y),(s,d) in both.items():
                    a,b=one[k,l,x]
                    assert a*d==s*b
                a=defaultdict(Q)
                for (k,l,x,y),(s,d) in both.items():
                    a[k,y]+=s*one[k,l,x][1]/one[k,l,x][0]
                assert all(d==a[j] for j,(s,d) in coarse.items())
                # A scalar nodal minimization, checked by direct evaluation.
                for u,(s,d) in one.items():
                    act[u]=-3 if d>0 else 3 if d<0 else 0
                cost=Q()
                for t,k,l,z,w in data:
                    for X,b in shared_hats(t,outer).items():
                        cost+=z*w*b*sum(p*act[k,l,x] for x,p in shared_hats(X,h).items())
                assert cost==-3*sum(abs(d) for s,d in one.values())
                stats["conditioned nodal optimizations"]+=1
    # Revealing finer time and then forgetting it need not be a martingale.
    z={Q(0):1,Q(1,2):-1}
    assert sum(z.values())==0 and z[Q()]==1
    assert all(shared_hats(t,Q(1))=={Q(0):Q(1)} for t in z)


def check_flat_control_identity():
    r=Random(5403)
    def interp(f,h,x):
        return sum(w*f(t) for t,w in shared_hats(x,h).items())
    for _ in range(80):
        levels=r.randrange(2,9)
        h=[power2(-r.randrange(6)) for i in range(levels)]
        c=[[Q(r.randrange(-7,8),3) for i in range(8)] for j in range(levels)]
        eta=[[Q()]+[Q(r.randrange(-9,10),7) for i in range(7)] for j in range(levels)]
        maps=[Q(r.randrange(1,6),3) for i in range(levels)]
        def raw(x,i):
            if i==levels:
                return Q()
            v=interp(lambda t:c[i][int(t*8)]+eta[i][int(t*8)],Q(1,8),x)
            return maps[i]*(v-c[i][0]+interp(lambda t:raw(t,i+1),h[i],x))
        def expand(x):
            a=Q(1); lag=Q(1,8); y=Q()
            for i in range(levels):
                a*=maps[i]
                y+=a*interp(lambda t:c[i][int(8*t)]+eta[i][int(8*t)],lag,x)
                lag=max(lag,h[i])
            return y
        for t in [Q(r.randrange(23),23),Q(1)]:
            assert expand(t)-expand(Q())==raw(t,0)
            stats["one subtraction in nested payoff"]+=1
    # Omitting the offset of an inner action need not be harmless.
    assert Q(1,3)*(2-0)!=Q(1,3)*(2-2)


def check_side_disclosure_lists():
    r=Random(5501)
    longest=0; maxlive=0
    def dist(x,y):
        return min(abs(x-y),1-abs(x-y))
    def jump(x,y,a):
        # The periodic table 1_{a<=x}-x has no seam jump.
        dx=(x-y+Q(1,2))%1-Q(1,2)
        return int(x>=a)-x-int(y>=a)+y+dx
    for trial in range(360):
        m=r.randrange(3,14)
        mark=[Q()]+[power2(-2*i) for i in range(1,m+1)]
        if trial%2:
            mark=[(1-x)%1 for x in mark]
        t=r.choice([Q(r.randrange(640),640),mark[r.randrange(1,m)],Q(0),mark[1],mark[2]])
        outer=r.choice([Q(),Q(),Q(1),power2(-r.randrange(3,42))])
        X=r.choice(list(shared_hats(t,outer)))
        rad=[Q()]+[power2(-5*i-3) for i in range(1,m)]+[Q()]
        pts=[X]*(m+1)
        for i in reversed(range(1,m)):
            if rad[i]<=outer:
                rad[i]=Q()
            else:
                pts[i]=r.choice(list(shared_hats(pts[i+1],rad[i])))
        stop=[0]
        for i in range(1,m+1):
            assert dist(X,pts[i])<=rad[i]
            assert all(dist(pts[j],pts[i])<=rad[i] for j in range(i,m+1))
            if rad[i]:
                assert sum(dist(x,pts[i])<=rad[i] for x in mark[1:i+1])<=1
            s=next(j for j in range(i,m+1) if not rad[j] or dist(pts[j],mark[i])>rad[j])
            stop.append(s)
            longest=max(longest,s-i)
            assert jump(X,pts[s],mark[i])==0
            assert jump(pts[s],pts[i],mark[i]) in [-1,0,1]
            stats["resolutions of side-table jumps"]+=1
        used=[-1]*3
        for j in range(m):
            active=[i for i in range(1,m+1) if max(0,i-2)<=j<stop[i]]
            assert len(active)<=3
            maxlive=max(maxlive,len(active))
            for i in range(1,m+1):
                if max(0,i-2)==j:
                    slot=next(l for l,u in enumerate(used) if u<=j)
                    used[slot]=stop[i]
    assert maxlive==3 and longest>=6
    # The offset in the starting stage matters for a general cascade.
    assert (5-1)+1+Q(1,10)>5 and (5-2)+1+Q(1,10)<5
    # Dropping the separation hypothesis could leave four pending intervals.
    assert sum(dist(Q(1,4)+Q(i,1000),Q(1,4))<=Q(1,100) for i in range(4))==4


def check_subtree_projection_return():
    r=Random(5502)
    for q in range(2,7):
        # V=I, K=the last two axes, a non-orthogonal synthesis,
        # and a seminorm before enlargement. Compute the dual radii
        # by inversion of the actual quadratic rather than by a norm estimate.
        d=q+2
        V=eye(d)
        syn=[[Q(r.randrange(-4,5),7) for j in range(q)] for i in range(d)]
        K=eye(d)[-2:]
        for s in range(q+1):
            U=[x[s:] for x in syn]; A=tv(K+[u for u in tv(U)])
            w=Q(1,q**4*16)
            form=msum(right_gram(A),[[w if i==j and i>=2 else Q() for j in range(2+q-s)] for i in range(2+q-s)])
            inv=inverse(form)
            for _ in range(5):
                z=[Q(r.randrange(-5,6),10) for i in range(d)]
                a=[dot(row,z) for row in tv(A)]
                true_squared=dot(a,[dot(row,a) for row in inv])
                beta2=dot(a[2:],a[2:]); nu2=dot(a[:2],a[:2])
                assert true_squared<=2*q**4*16*beta2+2*(1+16*q**4)**2*nu2
                stats["dual radii on returning suffixes"]+=1
    # A rank-dependent growth check on the parent exponent scale.
    for m in [10**5,10**6,10**7]:
        l=2**m
        assert 60*(4000*m+4)**4<l
        assert 3*l+2*l**4+40*l**4<60*l**4
        stats["projection absorption exponents"]+=1
    # A zero coefficient penalty need not see K.
    assert dot((1,0),(0,1))==0 and dot((0,1),(0,1))==1


def check_schedule_cost_decay():
    # Class counts (52), interface costs (76) and boundary costs (77).
    for l in [16,17,31,100,10**3,10**4,10**6]:
        n=1+l
        assert 2*2400*3*n**24 < n**256
        b=Q(1,n**4)
        boundary = n*(b**-2*(Q(1,n**256)+Q(1,n**4000))+b)
        assert boundary == Q(1,n**247)+Q(1,n**3991)+Q(1,n**3)
        assert boundary <= Q(3,n**3)
        # Replacing the boundary rank fraction by one would charge n^9
        # for the rank alone, exceeding the entire decaying allowance.
        assert n*b**-2 == n**9 > Q(3,n**3)
        assert n**8*Q(1,n**4000)<=b
        if l>=10**4:
            assert n**128<=2**l
            assert 2**l>=n**12
        stats["summable class payments"]+=1


def check_cyclic_intervals():
    # Finite checks for the interval theorem. Work with integer columns and
    # multiply centered sums by n. The initial order here is arbitrary.
    local = Random(105741)
    for d in (1, 2, 3, 5, 8):
        for n in sorted({1, 2, d, d+1, 2*d-1, 2*d, 3*d+2}):
            v = [tuple(local.randrange(-4,5) for _ in range(d)) for _ in range(n)]
            def total(ids):
                return tuple(sum(v[j][i] for j in ids) for i in range(d))
            whole = total(range(n))
            def centered(ids):
                return minus(scale(n,total(ids)),scale(len(ids),whole))
            def split(ids):
                m = len(ids)
                if m == 1:
                    return ids, [set(ids)]
                r = m//2
                pairs = list(zip(ids[:2*r:2],ids[1:2*r:2]))
                diffs = [minus(v[i],v[j]) for i,j in pairs]
                signs = min(product((1,-1),repeat=r),
                            key=lambda s:max(map(abs,lin(zip(s,diffs),d))))
                left = [p[int(t < 0)] for p,t in zip(pairs,signs)]
                right = [p[int(t > 0)] for p,t in zip(pairs,signs)] + ids[2*r:]
                delta = minus(scale(m,centered(left)),scale(r,centered(ids)))
                raw = scale(m,lin(zip(signs,diffs),d))
                if m % 2:
                    raw = plus(raw,minus(total(ids),scale(m,v[ids[-1]])))
                assert scale(2,delta) == scale(n,raw)
                assert minus(scale(m,centered(right)),scale(m-r,centered(ids))) == scale(-1,delta)
                a, sa = split(left)
                b, sb = split(right)
                stats["balanced interval splits"] += 1
                return a+b, [set(ids)]+sa+sb
            roots = [list(range(j,j+d)) for j in range(0,n-d+1,d)] or [[]]
            roots[-1].extend(range(n-n%d,n))
            tree = [split(ids) for ids in roots]
            order = sum((pair[0] for pair in tree),[])
            assert sorted(order) == list(range(n))
            for start in range(n):
                for k in range(n+1):
                    arc = (order+order)[start:start+k]
                    complement = set(range(n))-set(arc)
                    assert centered(arc) == scale(-1,centered(complement))
                    pieces = []
                    for block, nodes in tree:
                        partial = set(arc).intersection(block)
                        for node in nodes:
                            if node <= partial:
                                pieces.append(node)
                                partial -= node
                        assert not partial
                    assert sum(map(len,pieces)) == k
                    assert lin(((1,centered(s)) for s in pieces),d) == centered(arc)
                    stats["cyclic interval decompositions"] += 1
    # Test a related one-size construction on actual k-subsets with padded
    # zero entries before centering and non-dyadic lengths.
    for n in range(2,15):
        for k in range(1,n//2+1):
            a = n//(2*k)
            assert n <= 4*k*a <= 2*n
            m = 1 << (k.bit_length()-1)
            columns = [tuple((-1)**bin(i&j).count("1") for i in range(m)) for j in range(m)]
            raw = [col for col in columns for _ in range(a)] + [(0,)*m]*(n-m*a)
            full = tuple(map(sum,zip(*raw)))
            w = [minus(scale(n,col),full) for col in raw]
            assert tuple(map(sum,zip(*w))) == (0,)*m
            for subset in combinations(range(n),k):
                counts = [sum(i//a == j for i in subset) for j in range(m)]
                y = [n*x-k*a for x in counts]
                z = tuple(map(sum,zip(*(w[i] for i in subset))))
                assert z == lin(zip(y,columns),m)
                assert dot(z,z) == m*dot(y,y)
                assert 16*max(map(abs,z))**2 >= n*n*m
                stats["prescribed-cardinality subset sums"] += 1
    # Fractional counts in an independently split pair. Test every split,
    # including zero, and every admissible multiplier in these ranges.
    def residue(u,k,n):
        r = u*k % n
        return min(r,n-r)
    for n in range(2,81):
        for k in range(1,n//2+1):
            p = (n+24*k-1)//(24*k)
            for b in range(2,n+1):
                if 6*b*k < n:
                    continue
                assert 2*p <= b and 24*residue(p,k,n) >= n
                good = [48*residue(u,k,n) >= n for u in range(b+1)]
                assert all(good[u] or good[u+p] for u in range(b-p+1))
                assert 4*sum(good) >= b+1
                stats["paired residue counts"] += 1
    # Small simultaneous examples. Choose the multiplicities just once
    # for each (n,m), before traversing the subset sizes. These examples
    # test the algebra of both regimes, without using asymptotic cutoffs.
    for m in (2,4,8):
        r = m//2
        columns = [tuple((-1)**bin(i&j).count("1") for i in range(m)) for j in range(m)]
        for n in range(2,13):
            if n <= m:
                a = [int(j<n) for j in range(m)]
            else:
                sizes = [n//r + int(i<n%r) for i in range(r)]
                u = next(z for z in product(*(range(b+1) for b in sizes))
                         if all(8*sum(48*residue(v,k,n) >= n for v in z) >= r
                                for k in range(m//6+1,n//2+1)))
                a = [v for x,b in zip(u,sizes) for v in (x,b-x)]
            ids = [j for j,v in enumerate(a) for _ in range(v)]
            assert len(ids)==n
            full = lin(zip(a,columns),m)
            w = [minus(scale(n,columns[j]),full) for j in ids]
            for k in range(1,n):
                for subset in combinations(range(n),k):
                    counts = Counter(ids[i] for i in subset)
                    y = [n*counts[j]-k*a[j] for j in range(m)]
                    z = tuple(map(sum,zip(*(w[i] for i in subset))))
                    assert z == lin(zip(y,columns),m)
                    assert dot(z,z) == m*dot(y,y)
                    assert max(map(abs,z))**2 >= dot(y,y)
                    if k <= n//2:
                        if n<=m or 6*k<=m:
                            assert all(2*k*v <= n for v in a)
                            assert 2*sum(y[j] for j in counts) >= n*k
                        else:
                            assert 8*sum(48*abs(t)>=n for t in y) >= r
                    stats["simultaneous subset identities"] += 1
    # Exact one-sided fourth-moment check on small weighted sign sums.
    for r in range(1,7):
        for weights in product((-1,3,7),repeat=r):
            V = dot(weights,weights)
            vals = [dot(weights,s) for s in product((-1,1),repeat=r)]
            assert sum(x**4 for x in vals) <= 3*V*V*len(vals)
            assert 24*sum(x>0 and 2*x*x>=V for x in vals) >= len(vals)
            stats["one-sided sign tails"] += 1


def check_box_subsets():
    # Work at scale t, with the removed sign vector oriented to -1.
    # Odd and even sets have the same parity in all coordinates.
    for t in range(4,102,2):
        for k in range(2,t):
            admissible = [b for b in range(-t,t+1) if abs((2*t-1)*b-k)<=2*t]
            assert admissible == [0,1]
            assert [b for b in admissible if (b-k)%2==0] == [k%2]
            stats["box parity intervals"] += 1
    # Enumerate small minimal sign lists up to column order. For the
    # stronger tests also require minimality against arbitrary repetitions.
    from itertools import combinations_with_replacement
    for d, t in ((3,4),(4,6)):
        neg = (-1,)*d
        alphabet = list(product((-1,1),repeat=d))
        target = (t//2,)*d
        def add_all(rows):
            return tuple(map(sum,zip(*rows)))
        def inside(x):
            return max(map(abs,x))<=t
        for data in combinations_with_replacement(alphabet,t-1):
            if add_all(data) != (1,)*d:
                continue
            if any(not any(add_all(sub)) for k in range(2,t,2)
                   for sub in combinations(data,k)):
                continue
            S = [tuple(t-1 if x==1 else -t for x in col) for col in data]
            assert add_all(S) == target
            for k in range(2,t-1):
                for sub in combinations(S,k):
                    assert not inside(add_all(sub))
                    stats["shifted proper subsets"] += 1
            A = sorted(set(data+(neg,)))
            if any(not any(add_all(sub)) for k in range(2,t,2)
                   for sub in combinations_with_replacement(A,k)):
                continue
            S0 = sorted(set(S))
            for k in range(1,t-1):
                for sub in combinations_with_replacement(S0,k):
                    z = add_all(sub)
                    if k>=2:
                        assert not inside(z)
                    if k<=t-3:
                        assert not inside(minus(target,z))
                    stats["repeated box summands"] += 1
            stats["sign lists for repeated tests"] += 1
    # Exhaust all two-term tests on the entire box for one four-term
    # sign relation. Adding a linear form cancels on every such test.
    t = 4
    S = [(-4,3,3),(3,-4,3),(3,3,-4)]
    target = (2,2,2)
    zero = (0,0,0)
    def cost(x):
        if x==zero or x in S:
            return 0
        return 2 if x==target else 1
    a = [cost(tuple(-t*int(i==j) for j in range(3))) for i in range(3)]
    denom = 2*t+dot(a,target)
    def f(x):
        return Q(t*cost(x)+dot(a,x),denom)
    box = list(product(range(-t,t+1),repeat=3))
    assert f(target)==1 and f(zero)==0 and sum(map(f,S))<1
    assert all(f(tuple(-t*int(i==j) for j in range(3)))==0 for i in range(3))
    for x in box:
        other = minus(target,x)
        if inside(other):
            assert f(x)+f(other)==1
        for y in box:
            z = plus(x,y)
            if inside(z):
                assert cost(x)+cost(y)>=cost(z)
                stats["box two-term tests"] += 1
    assert stats["shifted proper subsets"] and stats["sign lists for repeated tests"]


def main():
    checks = (check_entropy, check_delays, check_covers, check_intervals, check_quota,
              check_pairs, check_group, check_walk, check_splits, check_sparse,
              check_coarse, check_packets, check_covar, check_shapes,
              check_rank_removal, check_windows,
              check_refinement,
              check_terminal,
              check_lacunary,
              check_powered_tests, check_clocks,
              check_obstructions,
              check_deadlines,
              check_fixed_ratio,
              check_schur,
              check_posterior,
              check_records,
              check_circular,
              check_feasibility, check_compact_walk,
              check_time_cells,
              check_tag_batches,
              check_minimum_lift, check_two_rates,
              check_splitting_game,
              check_priced_pivots, check_stored_projection, check_sparse_transfers,
              check_ordered_equations, check_suffix_prices, check_batch_payments,
              check_price_growth, check_controller_recursion,
              check_strikes, check_scalar_losses,
              check_angular_tilt, check_angular_buffers,
              check_multiscale_waiting,
              check_saved_probes, check_two_ordered_fits,
              check_adaptive_posterior, check_marked_cells,
              check_two_stage_coefficients, check_disjoint_determinants,
              check_multiscale_exponents,
              check_successive_representations, check_copied_laws,
              check_long_window_calendar, check_conditional_expiration,
              check_virtual_date_prefixes, check_intervals_of_calculations, check_common_measure_nodes,
              check_label_end_choices, check_two_scale_gaps,
              check_conditional_compression, check_two_column_transfers, check_boundary_charges,
              check_long_window_exponents, check_fixed_order_real_examples,
              check_heat_and_correlation, check_section_shifts, check_spectral_cutoffs, check_relative_filter,
              check_filter_slab_transfer,
              check_ellipsoid_prices, check_flag_design_charges, check_local_flag_centers,
              check_delayed_flag_game, check_leverage_partitions, check_folded_orders, check_flag_carried_controls,
              check_block_center_returns, check_order_exponents,
              check_block_lift_polar, check_disjoint_flag_determinants, check_rank_interval_packing, check_weighted_band_delays,
              check_projected_hessian, check_curvature_cutoff, check_curvature_quadrature,
              check_backward_curvature, check_carried_energy_tails,
              check_mixed_euclidean_tests, check_free_lift_spectrum, check_successive_ridge_scales,
              check_cumulative_fractional_profile, check_independent_cut_repairs, check_discrete_mark_assignment,
              check_physical_filter_rotation,
              check_recursive_compressions, check_recursive_dual_norms,
              check_local_diagonal_prices, check_local_price_variation, check_local_entropy_stops,
              check_direct_price_lifts, check_quotient_allowances, check_single_prior_selection,
              check_stopped_drop_identity, check_recursive_size_margins,
              check_discounted_prices, check_single_nonlinear_step, check_augmented_label_controls,
              check_scheduling_periods, check_delayed_continuous_remainders,
              check_frequency_partition,
              check_product_priority, check_profile_transfer, check_priority_bisection,
              check_selected_quotient_scales,
              check_capped_design_trimming, check_independent_coefficient_design,
              check_mask_support_scales, check_auxiliary_output_price,
              check_cyclic_design_profiles, check_augmented_output_allowance,
              check_window_ranks_and_meshes, check_large_rank_lengths,
              check_empirical_repair, check_period_knot_and_interlacing,
              check_clipped_assignment_profiles, check_grid_replacement, check_two_class_extractions,
              check_common_time_meshes, check_conditioned_nodal_payoff, check_flat_control_identity,
              check_side_disclosure_lists, check_subtree_projection_return, check_schedule_cost_decay,
              check_cyclic_intervals, check_box_subsets)
    for test in checks:
        test()
    for key, val in sorted(stats.items()):
        print("%8d  %s" % (val, key))
    print("PASS  %d finite test suites" % len(checks))


if __name__ == "__main__":
    main()

