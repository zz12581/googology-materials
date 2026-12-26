"""Reproducible checks for IBLP-R. Use python3 -B verify_iblp_rail.py.

Random samples and bounds only belong to the tests, never to the expansion.
No file I/O, network operations or third-party packages are needed.
"""
from collections import Counter
from random import Random
import iblp_repair as old
import iblp_rail as R


def go(A, ks):
    for k in ks: A = R.step(A,k)
    return A


def same(A,B): return A.stamp()==B.stamp()


def original(A,ks):
    B = R.Table(A)
    for k in ks:
        A = old.step(A,k,mode='old')
        B = R.step(B,k)
        assert A==B.rows and not B.heads and R.check(B)
    return B


def examples():
    S = old.seed()
    assert R.step(old.external(1),1).rows==S
    assert str(original(S,[2])[-1])=='(8,*7,*6,*5,4,3,2,1,0)4'
    assert len(original(old.external(0),[3,1,2]))==14
    A = original(S,old.ROUTE)
    assert old.gap_witness(A.rows)==(5,4)
    e=[]; B = R.step(A,2,e)
    assert len(A)==65 and len(B)==154 and R.check(B)
    assert e[0][:4]==('copy',65,5,60)
    u=e[0][4][4]
    assert 63<u<65 and B[64]==R.Row((62,63,u,65),2)
    assert B[64].key()>A[-1].key() and R.key(B[64])<R.key(A[-1])
    assert R.compare(B,A)==-1 and R.compare(A,B)==1
    used=[]
    for i in B.movies:
        C=B.take(i); D=R.step(C,2)
        assert C[-1].p==u and R.check(D) and R.compare(D,C)<0
        used.append((i,len(C.strip()),len(D)))
    assert used==[(75,6,85),(105,26,157),(107,28,134),(117,33,169)]
    print('old replay:',len(old.ROUTE),'exact; 65 ->',len(B),'first:',B[64],
          '; (new control, source length, child length):',used)

    J=go(old.external(1),[2,1,2]); u,v=J[-1].s[:2]
    assert 5<u<v<6 and J[5]==R.Row((4,5,u,v,6),2)
    assert J[6]==R.Row((u,v,6,7),2) and R.check(J)
    Y=J.take(6)
    assert Y.strip()==(R.Row((4,5,u),1), R.Row((4,5,u,v),2))
    assert R.step(Y,2).rows[5:]==(R.Row((u,v,6),1), R.Row((u,v,6,7),2))
    assert J.strip()[1]==R.Row((4,5,u,v,6),2,frozenset([v]))
    Z=R.step(J,2); assert Z[-1].M==frozenset([7]) and R.check(Z)
    print('J at u:',*R.step(Y,2).rows[5:],'; at v:',*Z.rows[6:])

    pre=[2,1,2,2,2]+[0]*4+[1,2]
    M=original(S,pre); C=S
    for k in pre:C=old.step(C,k)
    assert len(C)==36 and len(M)==28 and M.rows[:18]==C[:18]
    assert M[25].s[:4]==(10,11,16,17) and C[25].s[:4]==(10,11,12,13)
    out=[]
    for num in (18,10):
        L=M.take(num); heights=[num]
        for _ in range(4):
            L=R.step(L,2); assert R.check(L); heights.append(len(L))
        out.append(heights)
    assert out==[[18,35,52,67,72],[10,15,20,25,28]]
    print('C comparison: 36 vs 28 before cuts; R histories from lengths 18 and 10:',out)


def paired(v):
    assert v.L==2 and len(v.s)%2==0
    for x,y in zip(v.s[::2],v.s[1::2]):
        assert (R.real(x) and R.real(y) and x%2==0 and x+1==y) or (not R.real(x) and not R.real(y))


def entry(A,k):
    C = A[-1]; paired(C)
    assert C.d==2*k+2 and C.s[-2:]==(len(A)-1,len(A)) and not R.real(C.p)
    U,V = A.strip()
    assert U.s==C.s[:-2] and V.s==C.s[:-1] and C.p in V.M
    assert U.L==V.L==2


def enter(k):
    A=R.step(old.external(2*k),2)
    for _ in range(k+1):
        assert A[-1].p==len(A)-2
        A=R.step(A,1)
    entry(A,k)
    return A


def station(A,k,m):
    """Select m complete pairs, cut off just their last second row."""
    entry(A,k)
    n=len(A); e=[]; B=R.blocks(A,m,e)
    assert all(x[0]=='copy' for x in e) and len(B)==n+2*m-1
    X=A[-1].s+tuple(range(n+1,n+2*m+1))
    for i in range(1,m+1):
        r=n+2*i-2
        U,V=B.rows[r-1:r+1]
        assert U==R.Row(X[2*i:2*i+2*k+2],2)
        assert V==R.Row(U.s+(r+1,),2,frozenset([r]))
    return B.take(n+2*m-2)


def return_one(A,k,m):
    assert k>=2 and m>=2
    B=station(A,k,m); r=len(B)
    for _ in range(k):
        assert B[-1].p==r-2
        B=R.step(B,1)
    y=B[-1].p; assert not R.real(y)
    for _ in range(m-2):
        U,V=B.strip()
        assert U.d==2*k and V.d==2*k+1 and y in V.M
        assert U.s[2:]==B[-1].s[:-2] and V.s==U.s+(r-1,)
        B=R.step(B,1)
        assert B[-1].p==y
    entry(B,k-1)
    return B


def finish(A,m=3):
    assert m>=3
    B=station(A,1,m); t=len(B)-5; e=[]; C=R.step(B,2,e)
    assert [x[0] for x in e]==['copy','native','mark'] and R.check(C)
    assert e[1][-1]==(t+2,t+3) and e[2][-1]==(t+6,t+7)
    assert C.rows[t+4:]==tuple(v.mapped(lambda x:x+t) for v in old.step(old.seed(),2,mode='old')[4:])
    return C


def observe(D,ks):
    """Only [1], no tail deletions and no inspections of the archived data."""
    width=len(D); spine=[5,3,3,3,3,3]
    predicted=[2*j+1 for j,m in enumerate(reversed(ks),2) for _ in range(m-1)]
    actual=[]
    for i in range(len(spine)+len(predicted)):
        assert len(D)==width
        actual.append(D[-1].d)
        j=i-len(spine)
        if 0<=j<len(predicted)-1:
            e=[]; branch=R.step(D,4,e)
            assert [z[0] for z in e]==['copy']*3
            assert [v.d for v in branch.rows[width-1:]]==[predicted[j+1],predicted[j]-1]*3
        D=R.step(D,1)
    assert actual==spine+predicted
    return actual[len(spine):]


def nested(ms):
    k=len(ms)+1; A=enter(k); heights=[len(A)]
    for m in ms:
        A=return_one(A,k,m); k-=1; heights.append(len(A))
    B=finish(A)
    print('m:',ms,'heights:',heights,'->',len(B),'observed d:',observe(B,ms))
    return B


def high():
    tested=0
    for k in range(1,11):
        A=enter(k)
        if k==1:
            for m in (3,4,9): finish(A,m)
            continue
        for m in (2,3,k+2,13):
            B=return_one(A,k,m); assert R.check(B); tested+=1
    print('one-level returns:',tested,'for orders 2..10; last real packets also checked')
    A,B=nested((2,5)),nested((5,2))
    assert len(A)==len(B)==28 and A.rows[-6:]==B.rows[-6:] and A[-7]!=B[-7]
    assert [go(X,[1]*7)[-1].d for X in (A,B)]==[5,7]
    for degrees in ((3,2),(6,2,5),(3,7,2,5),(5,2,5,2,3)):
        nested(degrees)


def low():
    D=original(old.external(0),[3,0]); assert len(D)==6
    todo=[(D,0)];cnt=0
    while todo:
        A,i=todo.pop()
        if not A or i>=6 or len(A)>65:continue
        for k in range(4):
            B=R.step(A,k); C=old.step(A.rows,k,mode='old')
            assert not B.heads and B.rows==C and R.check(B)
            assert R.compare(B,A)==-1
            todo.append((B,i+1));cnt+=1
    print('030 comparisons with direct old evaluator:',cnt)


def sample():
    rng=Random(1979);cnt=Counter()
    for _ in range(350):
        A=R.Table(old.external(rng.randint(0,10)))
        for j in range(24):
            if not A or len(A)>90 or len(A.heads)>65: break
            if A.movies and rng.random()<.35:A=A.take(rng.choice(list(A.movies)))
            k=rng.choice([0,1,1,2,2,2,3,4]); e=[];B=R.step(A,k,e)
            assert R.check(B) and R.compare(B,A)==-1
            cnt['edges']+=1;cnt['private cuts']+=not R.real(A[-1].p) and k>0
            cnt['shadow rows with marks']+=sum(bool(v.M) and any(not R.real(x) for x in v.s) for v in B.rows[len(A)-1:])
            cnt['key ties']+=len(B)>=len(A) and R.key(A[-1])==R.key(B[len(A)-1])
            if k>=3 and j%4==0:
                T=R.step(A,2);assert same(T,B.take(len(T))) and same(R.step(A,1),B.take(len(A)))
                cnt['prefix pairs']+=1
            A=B
    print('deterministic stress:',dict(cnt))


if __name__=='__main__':
    if not __debug__: raise SystemExit('Use Python without -O: checks use assert.')
    examples(); high(); low(); sample(); print('PASS')
