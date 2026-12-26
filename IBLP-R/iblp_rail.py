"""IBLP-R: total transport by local image addresses and their source strips.

Python 3.10+, no dependencies beyond the companion iblp_repair.py for the
original Row / roots. A Fraction is a name in the layout, NOT an ordinal.
Physical endpoints are ints. An archived cell has its own immutable input
strip. Intermediate marks on archives are read only inside the chosen strip.
"""
from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain
from iblp_repair import Row, seed, external


def real(x): return isinstance(x, int)


@dataclass(frozen=True, eq=False)
class Cell:
    v: Row
    film: tuple                 # from p (from 1 if p=0) up to but excluding v.r


def walk(cells):
    seen = set()
    todo = list(cells)
    while todo:
        z = todo.pop()
        if z not in seen:
            seen.add(z)
            yield z
            todo.extend(z.film)


def archive(A):
    """Pin the real prefix as a DAG of complete source strips."""
    cells = []
    for v in A.rows:
        w = tuple(cells[max(v.p, 1)-1:]) if real(v.p) else A.movies[v.r]
        cells.append(Cell(v, w))
    return tuple(cells)


class Table:
    def __init__(self, rows=(), movies=None, heads=None):
        self.rows = tuple(rows)
        self.movies = {} if movies is None else movies
        self.heads = {}
        if not heads: return
        # Keep exactly the auxiliaries reachable after a cut. A head is
        # rooted at point 1 and ends *at*, not beyond, its address.
        todo = [x for v in self.rows for x in v.s if not real(x)]
        seen = set()
        stack = list(chain.from_iterable(self.movies.values()))
        while todo or stack:
            if todo:
                x = todo.pop()
                if x in self.heads: continue
                self.heads[x] = heads[x]
                stack.extend(heads[x])
            else:
                t = stack.pop()
                if t in seen: continue
                seen.add(t)
                todo.extend(x for x in t.v.s if not real(x))
                stack.extend(t.film)

    def __len__(self): return len(self.rows)
    def __getitem__(self, i): return self.rows[i]
    def __str__(self): return ' '.join(map(str, self.rows))

    def take(self, n):
        n = max(n, 0)
        return Table(self.rows[:n], {i:w for i,w in self.movies.items() if i<=n},self.heads)

    def strip(self):
        p = self[-1].p
        if not p: return ()
        return self.rows[p-1:-1] if real(p) else tuple(z.v for z in self.movies[len(self)])

    def stamp(self):
        """Literal comparison modulo incidental Python object sharing."""
        flat = {}
        labels = {}
        for cell in sorted(walk(chain.from_iterable((*self.heads.values(), *self.movies.values()))),
                           key=lambda z:z.v.r):
            key = (cell.v, tuple(labels[y] for y in cell.film))
            labels[cell] = flat.setdefault(key, len(flat))
        def word(w): return tuple(labels[z] for z in w)
        # Re-encode with a canonical order of traversal independent of ties.
        ref = {}
        code = []
        layers = {}
        for (v,w),i in flat.items(): layers.setdefault(v.r,[]).append((v,w,i))
        for x in sorted(layers):
            layer = [(v,tuple(ref[u] for u in w),i) for v,w,i in layers[x]]
            for v, w, i in sorted(layer, key=lambda t:(t[0].s,t[0].L,sorted(t[0].M),t[1])):
                ref[i] = len(code)
                code.append((v,w))
        def table(d): return tuple((k,tuple(ref[i] for i in word(w))) for k,w in sorted(d.items()))
        return self.rows, table(self.movies), table(self.heads), tuple(code)


def names(A, C, W):
    """Extend the old partial map injectively over the finite layout.
    Use the first available unit gap for each group of fresh addresses.
    The previous layout stays fixed. Real points 0 and 1 are protected.
    """
    n = len(A)
    known = dict(zip(C.s[:C.d], C.s[C.L:]))
    low = C.a if real(C.a) else 2
    for i in range(low): known[i] = i
    for j, v in enumerate((*W,C)): known[v.r] = n+j
    xs = sorted(set(range(n+1)).union(A.heads))
    holes = []
    occupied = sorted(A.heads)
    a = None
    for x in xs:
        if x not in known:
            holes.append(x)
            continue
        b = known[x]
        if a is not None: assert a < b
        if holes:
            end = min(b, int(a)+1)
            # Different from every already used address. Never land on an int.
            index = bisect_right(occupied,a)
            bound = min(occupied[index],end) if index<len(occupied) else end
            for j,y in enumerate(holes,1):
                known[y] = a+(bound-a)*Fraction(j,len(holes)+1)
                assert known[y]>1 and known[y].denominator>1
            holes = []
        a = b
    assert not holes
    return known


def transport(A, f, need):
    """Archive and lift only if a new latent address is actually used."""
    if not need: return {}, {}
    pinned = archive(A)
    def lead(x): return pinned[:x-1] if real(x) else A.heads[x]
    h = f[0]
    if h:
        pre = lead(h)
        bridge = Row((0,1),1) if h==1 else Row((0,1,h),2)
        top = pre+(Cell(bridge,pre),)
    else:
        top = lead(f[1])
    pool = tuple(walk(chain(pinned,chain.from_iterable(A.heads.values()))))
    lift = {}
    for z in sorted(pool,key=lambda z:z.v.r):
        suffix = tuple(lift[b] for b in z.film)
        extra = ((top[-1],) if h else top) if z.v.p==0 else ()
        lift[z] = Cell(z.v.mapped(f.__getitem__), extra+suffix)
    new = {f[x]:top+tuple(lift[b] for b in lead(x)) for x in f
           if x and not real(f[x]) and f[x] not in A.heads}
    lift.update({('real',i):lift[z] for i,z in enumerate(pinned,1)})
    return lift,new


def trace(rows, b, x):
    seq = []
    while b>x:
        if b not in rows: return ()
        seq.append(b)
        b = rows[b].p
    return tuple(seq) if b==x else ()


def log(events, *record):
    if events is not None: events.append(record)


def raw(A, events=None):
    n = len(A)
    C = A[-1]
    P = C.p
    assert P
    W = A.strip()
    assert W and W[0].r==P
    f = names(A,C,W)
    img = f.__getitem__
    refs = {x for v in (*W,C) for x in v.s}
    fresh = {x:f[x] for x in refs if not real(f[x]) and f[x] not in A.heads}
    log(events, 'copy', n,P,len(W),fresh)
    # W may be a virtual film; never use a physical row at a coincident
    # integer inside that film in place of its pinned occurrence.
    slots = {v.r:v for v in W}
    old = {v.r:v for v in A.rows} if real(P) else slots
    def keep(v,b):
        if not real(P) and v is C: return False
        j = v.s.index(b)-v.L
        t = trace(old,b,v.s[j])
        if not t: return False
        if all(y in slots for y in t): return True
        if not real(P): return False
        u = next(y for y in t if y<P)
        x,y = v.s[j:j+2]
        if not (real(C.a) and real(x) and x<C.a): return False
        if u<C.a: return True
        # The old next-source test, supplemented by an explicit fixed-prefix
        # check when a local address has no visible ordering certificate.
        return (f[u] in C.M and real(f[y]) and f[y]<=C.a and
                real(f[v.s[v.L+j+1]]))
    want = {v.r for v in W if not real(f[v.p])}
    lift, extra = transport(A, f, fresh or want)
    attached = A.movies.get(n, ())
    films = {i:w for i,w in A.movies.items() if i<n}
    rows = list(A.rows[:-1])
    for i,v in enumerate((*W,C)):
        z = Row(tuple(map(img,v.s)),v.L,frozenset(f[b] for b in v.M if keep(v,b)))
        if v.r in want:
            if real(P):
                films[z.r] = lift[('real',v.r)].film
            else:
                films[z.r] = lift[attached[i]].film
        rows.append(z)
    return Table(rows,films,A.heads|extra)


def key(v):
    body = tuple(x for x in reversed(v.s[v.L:]) if real(x))
    a = v.a
    return body+((1,0) if not real(a) or (a<=1 and not real(v.s[v.L])) else (a,))


def marked(done, v, rec, events):
    """Replay only certified parallel packets; no unmarked guess."""
    for b in sorted(v.M):
        j = v.s.index(b)-v.L
        x,y = v.s[j:j+2]
        t = trace(done,b,x)
        if not t or not (Z:=rec.get(t[-1])): continue
        h = len(Z)
        if not all((l+1 in done[u].s and rec.get(u)==tuple(range(l+1,l+h+1)))
                   for u,l in zip(t,t[1:])): continue
        # The new inputs must not straddle the central columns. For a
        # genuine overlap require the image slot at or beyond the last source.
        R = tuple(range(b+1,b+h+1))
        dest = v.s[v.L+j+1]
        if not (x<Z[0] and Z[-1]<y and b>=v.e and real(dest) and R[-1]<dest): continue
        if set(Z+R).intersection(v.s) or set(Z).intersection(R): continue
        old = dict(zip(v.s[:v.d],v.s[v.L:]))
        old.update(zip(Z,R))
        u = Row(tuple(sorted(v.s+Z+R)),v.L+h,v.M.union(R))
        if u.p!=v.p or u.e!=v.e or dict(zip(u.s[:u.d],u.s[u.L:]))!=old: continue
        log(events,'mark',v.r,b,t,Z,R)
        v = u
    return v


def native(v, rows, film, events):
    if v.d==1 or v.d>v.L: return (v,),()
    area = rows if film is None else {z.v.r:z.v for z in film}
    x, rev = v.e, []
    while x in area:
        x = area[x].q
        if x<=v.p or x not in area: break
        rev.append(x)
    if not rev: return (v,),()
    Z = tuple(reversed(rev))
    h,r = len(Z),v.r
    log(events,'native',r,v.p,v.e,Z)
    fam = []
    for i in range(h+1):
        mid = () if v.d==v.L and i==h else ((Z+(v.e,))[i],)
        s = v.s[:v.d]+Z[:i]+mid+v.s[v.L:]+tuple(range(r+1,r+i+1))
        fam.append(Row(s,len(s)-v.d-i,v.M.union(range(r,r+i))))
    return fam,Z


def blocks(A,m,events=None):
    if not isinstance(A,Table): A = Table(A)
    assert m>=0
    n = len(A)
    if not n or not m or not A[-1].p: return A.take(n-1)
    B = A
    for _ in range(m): B = raw(B,events)
    B = B.take(len(B)-1)
    addr = [*range(len(B)+1)]
    def move(x):
        if real(x): return addr[x]
        i = int(x)+1
        return addr[i]+x-i
    # A shadow cell ends below its caller. Renaming old points never
    # identifies a shadow with a newly inserted family member.
    memo = {}
    def shift(w):
        todo = list(w)
        later = set()
        while todo:
            z = todo.pop()
            if z in memo or z in later: continue
            later.add(z)
            todo.extend(z.film)
        for z in sorted(later,key=lambda z:z.v.r):
            memo[z] = Cell(z.v.mapped(move),tuple(memo[y] for y in z.film))
        return tuple(memo[y] for y in w)
    done = {v.r:v for v in B.rows[:n-1]}
    films = {i:w for i,w in B.movies.items() if i<n}
    rec = {}
    for v0 in B.rows[n-1:]:
        addr[v0.r] = len(done)+1
        v = v0.mapped(move)
        film = None if real(v.p) else shift(B.movies[v0.r])
        v = marked(done,v,rec,events)
        fam,Z = native(v,done,film,events)
        if Z: rec[v.r] = Z
        for z in fam:
            if not real(z.p):
                assert film is not None
                part = tuple(t for t in film if t.v.r>=z.p)
                if z.r>v.r:
                    pinned = archive(Table(tuple(done.values()),films))
                    # The preceding segment is a PRIVATE film, not the
                    # real prefix. Existing real marks at b<r must not be
                    # rebound to an unrelated cell bearing the same label.
                    # On these archived occurrences keep the family links.
                    part += tuple(Cell(t.v._replace(M=frozenset(b for b in t.v.M if b>=v.r)),
                                       t.film) for t in pinned[v.r-1:])
                films[z.r] = part
            done[z.r] = z
    heads = {move(x):shift(w) for x,w in B.heads.items()}
    out = Table(done.values(),films,heads)
    assert key(out[n-1])<=key(A[-1]), (out[n-1],A[-1])
    return out


def step(A,k,events=None):
    assert k>=0
    if k==1: return blocks(A,1,events).take(len(A))
    return blocks(A,max(0,k-1),events)


def check(A):
    def row(v):
        assert v.d>=1 and v.L>=1 and v.L<=v.d+1
        assert 0<=v.a and all(x<y for x,y in zip(v.s,v.s[1:]))
        assert v.M.issubset(v.s[v.L+1:-1])
        for x in v.s: assert real(x) or (x>1 and x.denominator>1 and x in A.heads)
    def rail(w,p,r):
        assert tuple(z.v.r for z in w)==tuple(sorted(set(z.v.r for z in w)))
        assert (w[0].v.r==p and w[-1].v.r<r) if w else p==r
    assert set(A.movies)=={v.r for v in A if not real(v.p)}
    prev = {}
    for i,v in enumerate(A,1):
        assert v.r==i
        row(v)
        if i in A.movies: rail(A.movies[i],v.p,i)
        for b in v.M: assert trace(prev,b,v.s[v.s.index(b)-v.L]),v
        prev[i] = v
    for x,w in A.heads.items(): rail(w,1,x)
    for z in walk(chain.from_iterable((*A.heads.values(), *A.movies.values()))):
        row(z.v)
        rail(z.film,max(1,z.v.p),z.v.r)
    return True


def compare(A,B):
    """On the generated domain, first projected key then local [1] ties."""
    if not isinstance(A,Table): A = Table(A)
    if not isinstance(B,Table): B = Table(B)
    for n,(a,b) in enumerate(zip(A,B),1):
        if a==b and (not A.heads and not B.heads or A.take(n).stamp()==B.take(n).stamp()): continue
        if key(a)!=key(b): return -1 if key(a)<key(b) else 1
        l,r = A.take(n),B.take(n)
        x,y = l.stamp(),r.stamp()
        while len(l)==len(r)==n:
            l,r = step(l,1),step(r,1)
            if l.stamp()==y: return 1
            if r.stamp()==x: return -1
            if len(l)<n: return -1
            if len(r)<n: return 1
        raise ValueError('outside the common generated domain')
    return (len(A)>len(B))-(len(A)<len(B))
