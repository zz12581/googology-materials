"""IBLP: a tree-closed variant, with an independent replay of the 65-row example.

Python >= 3.10; no packages, network, file writes or computation cutoffs.
Run: python3 iblp_repair.py [optional original minimum-proof markdown]
Public functions: seed(), external(i), step(A, k), blocks(A, m), check(A).
Patterns are tuples of rows, indexed by physical row number via A[r-1].
The optional mode='old' is a reference for the supplied path, not a total
implementation on arbitrary input. All traces here have to hit the threshold.
"""
from __future__ import annotations

import re
import sys
from collections import Counter
from pathlib import Path
from typing import NamedTuple


class Row(NamedTuple):
    s: tuple[int, ...]
    L: int
    M: frozenset[int] = frozenset()

    @property
    def d(self): return len(self.s) - self.L

    @property
    def a(self): return self.s[0]

    @property
    def p(self): return self.s[-self.L - 1]

    @property
    def e(self): return self.s[-self.L]

    @property
    def q(self): return self.s[-2]

    @property
    def r(self): return self.s[-1]

    def key(self): return self.s[self.L:][::-1] + (self.a,)

    def mapped(self, f):
        return Row(tuple(map(f, self.s)), self.L, frozenset(map(f, self.M)))

    def __str__(self):
        nums = ('*' * (x in self.M) + str(x) for x in reversed(self.s))
        return '(' + ','.join(nums) + ')' + str(self.L)


def parse(text):
    def one(s, length):
        fields = s.split(',')
        return Row(tuple(int(x.lstrip('*')) for x in fields[::-1]), int(length),
                   frozenset(int(x[1:]) for x in fields if x.startswith('*')))
    return tuple(one(s, length) for s, length in re.findall(r'\(([\d,*]+)\)(\d+)', text))


def seed():
    return parse('(1,0)1(2,1,0)1(3,2,1,0)2(4,*3,2,1,0)2(5,4,3,2)2')


def external(i):
    assert i >= 0
    return seed()[:2] + tuple(Row(tuple(range(j+1)), 2, frozenset(range(3, j)))
                              for j in range(3, i+5))


def path(A, x, y):
    """Closed q-path, in increasing order; raises on a non-ancestor."""
    rev = [y]
    while rev[-1] > x:
        rev.append(A[rev[-1]-1].q)
    if rev[-1] != x:
        raise ValueError(f'{x} is not an ancestor of {y}')
    return tuple(reversed(rev))


def check(A):
    """Check the invariant, independently of the algorithm producing the rows."""
    stack = [0]
    for r, v in enumerate(A, 1):
        assert v.r == r and 0 <= v.a and all(x < y for x,y in zip(v.s, v.s[1:])), v
        assert (v.L == v.d == 1 or
                v.d >= 2 and 1 <= v.L <= v.d+1 and (v.L != 1 or v.d == 2)), v
        assert v.M.issubset(v.s), v
        while stack and stack[-1] != v.q:
            stack.pop()
        assert stack and set(v.s[:-1]) <= set(stack), (r, v)
        assert v.s[:v.d] == tuple(stack[stack.index(v.a):stack.index(v.p)+1]), (r, v)
        stack.append(r)
    return True


def gap_witness(A):
    """A pair (row, missing point) for the *original* first full copy."""
    if not A or A[-1].p == 0:
        return None
    C = A[-1]
    domain = set(C.s[:C.d])
    for v in A[C.p-1:]:
        for x in v.s:
            if C.a <= x < C.p and x not in domain:
                return v.r, x
    return None


def trace(A, b, x):
    t = [b]
    while t[-1] > x:
        t.append(A[t[-1]-1].p)
    return tuple(t) if len(t) > 1 and t[-1] == x else ()


def raw(A, threshold='next'):
    """One copy including its last working row. No artificial value for a hole."""
    C = A[-1]
    P, a, n = C.p, C.a, len(A)
    assert P > 0
    partial = dict(zip(C.s[:C.d], C.s[C.L:]))

    def f(x):
        if x < a: return x
        if x >= P: return x+n-P
        return partial[x]  # KeyError is intentional if an actual address is absent.

    def survives(v, b):
        j = v.s.index(b)-v.L
        if not 0 <= j < v.d-1:
            return False
        t = trace(A, b, v.s[j])
        if not t: return False
        if t[-2] >= P: return True
        u = next(x for x in t if x < P)
        if u < a: return True
        y = v.s[j + (threshold == 'next')]
        return (u in partial and partial[u] in C.M and f(y) <= a)

    return A[:-1] + tuple(Row(tuple(map(f, v.s)), v.L,
                              frozenset(f(b) for b in v.M if survives(v, b)))
                         for v in A[P-1:])


def bump(stat, name):
    if stat is not None: stat[name] += 1


def mark(A, v, rec, mode, stat, events):
    """Process the frozen original stars, then optional implicit stars."""
    frozen = [(b, True) for b in sorted(v.M)]
    if mode == 'repair':
        frozen += [(b, False) for b in v.s[v.L+1:-1] if b not in v.M]
    for b, marked in frozen:
        j = v.s.index(b)-v.L
        if not 0 <= j < v.d-1: continue
        x, y = v.s[j:j+2]
        t = trace(A, b, x)
        if not t or not (Z := rec.get(t[-2])): continue
        if any(z+1 not in A[u-1].s for u,z in zip(t[:-2], t[1:-1])): continue
        h = len(Z)
        W = tuple(range(b+1,b+h+1))
        if mode != 'old':
            if not (v.p <= b and W[-1] < v.s[v.L+j+1]
                    and Z == path(A, x, y)[1:-1]
                    and set(W) <= set(path(A, 0, v.r-1))):
                if marked: bump(stat, 'guard_rejected')
                continue
        if not marked:
            bump(stat, 'implicit')
            if events is not None:
                events.append(('implicit', v.r, b, t, Z, W))
        else:
            bump(stat, 'ordinary')
        v = Row(tuple(sorted(set(v.s).union(Z, W))), v.L+h,
                frozenset((v.M - set(Z)).union(W, (b,))))
    return v


def align(A, v, stat=None, events=None):
    """Left alignment. Only if D has a real gap. The q-parent is unchanged."""
    d = v.d
    D = path(A, v.a, v.p)
    if len(D) == d: return v
    assert len(D) > d and d >= 2
    # Keep H. For long rows make the overlap as small as the path allows.
    H = v.s[v.L]
    h = len(path(A, v.a, H))-1
    L1 = min(max(d, v.L), h)
    s = D[:d]+v.s[-L1:]
    out = Row(s, L1, v.M.intersection(s))
    assert out.q == v.q and out.s[L1] == H and out.key() <= v.key()
    if v.L >= d-1: assert out.key() == v.key()
    bump(stat, 'aligned')
    if events is not None: events.append(('align', v.r, str(v), str(out)))
    return out


def family(A, v):
    """Original native completion, using the top row and backward deletion."""
    if v.d == 1 or v.d > v.L: return (v,), ()
    Z = path(A, v.p, v.e)[1:-1]
    if not Z: return (v,), ()
    h, r = len(Z), v.r
    top = Row(tuple(sorted(set(v.s).union(Z, range(r+1,r+h+1)))), v.L+h,
              v.M.union(range(r,r+h)))
    rev = [top]
    for i in range(h, 0, -1):
        u = rev[-1]
        exceptional = (i == h and v.d == v.L)
        delete = {r+i} if exceptional else {r+i, u.e}
        rev.append(Row(tuple(k for k in u.s if k not in delete),
                       u.L-(not exceptional), u.M.difference(delete | {r+i-1})))
    return tuple(reversed(rev)), Z


def blocks(A, m, *, mode='repair', threshold='next', stat=None, events=None):
    """den2 E(A,m): m full copies. No fallback-to-deletion on a failed copy."""
    assert m >= 0 and mode in ('repair','align','old') and threshold in ('next','self')
    if not A: return ()
    if m == 0 or A[-1].p == 0: return A[:-1]
    n = len(A)
    work = A
    for _ in range(m): work = raw(work, threshold)
    # addr maps old physical IDs to scanned family bases. This is lazy shifting.
    addr = list(range(len(work)+1))
    done = list(A[:-1])
    rec = {}
    for v0 in work[n-1:-1]:
        addr[v0.r] = len(done)+1
        v = v0.mapped(addr.__getitem__)
        v = mark(done, v, rec, mode, stat, events)
        if mode != 'old': v = align(done, v, stat, events)
        fam, Z = family(done, v)
        if Z: rec[v.r] = Z
        done.extend(fam)
    result = tuple(done)
    if mode != 'old':
        assert result[n-1].key() < A[-1].key()
    return result


def step(A, k, **kw):
    """Bracket notation: [0] deletes; [1] takes the length-n prefix; [2] = E(A,1)."""
    assert k >= 0
    if k == 0: return A[:-1]
    if k == 1: return blocks(A, 1, **kw)[:len(A)]
    return blocks(A, k-1, **kw)


ROUTE = ([0,3,1,2]+[0]*3+[2]+[0]*4+[3]+[1]*3+[2]+[0]*17+
         [2]+[1]*2+[2]+[0]*26+[1]*109+[2])


def replay(md=None, threshold='next'):
    expected = None
    if md:
        expected = parse(Path(md).read_text(encoding='utf-8').split('## 附录')[-1])
        assert len(expected) == 65
    old = new = seed()
    stat = Counter()
    first = None
    events = []
    for i,k in enumerate(ROUTE, 1):
        if i == len(ROUTE): prev = old
        assert gap_witness(old) is None
        old = step(old, k, mode='old', threshold=threshold)
        new = step(new, k, threshold=threshold, stat=stat, events=events)
        check(new)
        if first is None and old != new: first = i
    print('filter:', threshold, 'steps:', len(ROUTE), 'first different step:', first)
    print('old:', len(old), old[-1], 'missing:', gap_witness(old))
    print('matches all 65 rows:', old == expected if md else 'not given')
    print('new:', len(new), new[-1], 'missing:', gap_witness(new), 'events:', events[:5])
    print('equal first 64 rows:', old[:64] == new[:64], 'statistics:', dict(stat))
    ev = []
    bare = step(prev, 2, mode='align', threshold=threshold, events=ev)
    print('alignment only:', len(bare), *(str(v) for v in bare[64:]), 'events:', ev[:4])
    check(bare)
    assert first == 174 and len(old) == len(new) == 65
    assert not md or old == expected
    assert gap_witness(old) == (5,4) and old[:64] == new[:64]
    assert str(new[-1]) == '(65,*64,*63,62,*56,47,31,5,4,3,2,1,0)7'
    assert len(bare) == 66 and bare[64].key() == old[64].key()
    for A in (bare,new):
        assert gap_witness(A) is None
        check(step(A,3,threshold=threshold))
    return old, new, bare, first


if __name__ == '__main__':
    for threshold in ('next', 'self'):
        replay(sys.argv[1] if len(sys.argv)>1 else None, threshold)
