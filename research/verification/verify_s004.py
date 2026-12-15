"""Exact S004 local-weight certificate and small independent regressions; no snake search."""
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from random import Random

# Upper triangle: W(r,k) for k=r+1,...,9; W(k,r)=-W(r,k).
W = {1: [-3,-10,-1,-8,1,-6,3,0], 2: [-7,-14,-15,-20,-13,-18,-11],
     3: [-7,-14,-17,-22,-25,-30], 4: [-2,-8,-14,-20,-26],
     5: [3,-1,-5,-9], 6: [4,0,-4], 7: [4,0], 8: [1]}

def w(r,k):
    return W[r][k-r-1] if r<k else -w(k,r) if k<r else 0

def flags(r,e,q,t):
    A = int(r==2 and e==0 and q==1 and t==0)
    B = int(r==2 and ((e==0 and q==1 and t==1) or (e==1 and q==0 and t==1)))
    C = int(r==2 and e==1 and q==0 and t==0)
    return A,B,C

def potential(r,e,q,t,K):
    A,B,C = flags(r,e,q,t)
    return 48-16*r-2*q-9*e-6*(r-2)*(r-3)+8*t+sum(w(r,k) for k in K)-14*A-8*B-10*C

def verify_certificate():
    maxima = defaultdict(lambda: -10000)
    count=0
    for r in (1,2,3):
        for e in range(3):
            for K in combinations_with_replacement(range(1,10),r):
                if r==1 and K==(1,): continue
                h=r-K.count(1)
                for t in range(h*(h-1)//2+1):
                    v=2*(9-r)-e-r*(10-r)+sum(K)-2*t
                    if v%2 or not 0<=v<=2*(8-r): continue
                    q=v//2
                    if r==2 and e==0 and q==0: continue
                    val=potential(r,e,q,t,K)
                    assert val<=0,(r,e,q,t,K,val)
                    maxima[r,e,t]=max(maxima[r,e,t],val)
                    count+=1
    print('local profiles', count, 'maxima', sorted(maxima.items()))
    for r,l in [(4,6),(5,4),(6,4),(7,4),(8,4),(9,4)]:
        B=max(w(r,k)+l*k for k in range(1,10))
        c=48-16*r-6*(r-2)*(r-3)+l*(2*(9-r)-r*(10-r))+r*B
        assert l>=4 and c<=0
        print('high',r,l,B,c)
    for s in (243,244,245):
        base=48*(512-s)-16*(4606-16*s)-2*(s-2)-9*16-6*(3076-12*s)
        assert base==278*s-67716
    assert 278*244-67716-28-30==58
    assert 278*243-67716==-162
    print('certificate: 244 vertices excluded, exact margin 58')

def check(p):
    S=set(p);s=len(p);P={p[0],p[-1]};T=set(range(512))-S
    assert len(S)==s and s>33
    ds=[1<<i for i in range(9)]
    def N(x):return {x^d for d in ds}
    for i,x in enumerate(p):
        assert N(x)&S==set(p[max(0,i-1):i]+p[i+1:i+2])
    r={x:len(N(x)&T) for x in T}
    e={x:len(N(x)&P) for x in T}
    assert min(r.values())>=1
    F=sum(1 for x in T for a,b in combinations(ds,2) if not x&(a|b) and {x^a,x^b,x^a^b}<=T)
    qs=ts=total=0; A=[]; B=defaultdict(list); C=[]; H=[]
    for x in T:
        K=tuple(sorted(r[y] for y in N(x)&T))
        q=sum(x^a^b in S for a,b in combinations(N(x)&S,2))
        t=sum(x^a^b in T for a,b in combinations(N(x)&T,2))
        assert 2*q==2*(9-r[x])-e[x]-r[x]*(10-r[x])+sum(K)-2*t
        assert q<=max(0,8-r[x]) and t<=(r[x]-K.count(1))*(r[x]-K.count(1)-1)//2
        assert sum((r[x]^r[y])&1 for y in N(x)&T)%2==e[x]%2
        H.extend(x^y for y in N(x)&T if x<y and (r[x]^r[y])&1)
        if r[x]==1: assert K!=(1,)
        if r[x]==2 and e[x]==0: assert q>=1
        z=potential(r[x],e[x],q,t,K);assert z<=0;total+=z;qs+=q;ts+=t
        a,b,c=flags(r[x],e[x],q,t)
        if a or b:
            y,z=N(x)&T;v=x^y^z
            if a:
                assert v in P;A.append(v)
                path=p if v==p[0] else p[::-1]
                assert x==v^(path[1]^path[2])^(path[2]^path[3])
            if b:
                assert v in T
                if e[x]==0:
                    assert r[v]>=7 and sorted((r[y],r[z])) in ([2,4],[3,3])
                else:assert sorted((r[y],r[z]))==[2,3]
                B[tuple(sorted((x,y,z,v)))].append(x)
        if c:
            y=next(y for y in N(x)&T if r[y]==1)
            assert e[y]==1;C.append((x,y))
    assert len(set(A))==len(A)<=2
    pairs=C[:]; dup=0
    for square,owners in B.items():
        assert len(owners)<=2
        if len(owners)==2:
            x,y=owners;assert e[x]==e[y]==1 and y in N(x);pairs.append((x,y));dup+=1
    assert len({x for pair in pairs for x in pair})==2*len(pairs)
    assert all(e[x]==e[y]==1 and y in N(x) for x,y in pairs)
    D=(p[0]^p[-1]).bit_count(); assert D>=2
    assert len(pairs)<=(3 if D==3 else 0)
    assert len(B)<=F
    assert qs==s-2 and ts==4*F and sum(e.values())==16
    assert sum(r.values())==4606-16*s
    assert sum((v-2)*(v-3) for v in r.values())==3076-12*s+4*F
    assert total==278*s-67716+8*(F-len(B))-8*dup-14*len(A)-10*len(C)
    syndrome=0
    for d in H:syndrome^=d
    assert syndrome==p[0]^p[1]^p[-2]^p[-1]
    # Re-audit the older S003 inequalities independently.
    a1=sum(v==1 for v in r.values());pen=2*a1+sum((v-3)*(10-v) for v in r.values() if v>=4)
    assert 88*s+pen<=4*(5387 if s%2 else 5403)
    return D,dup,len(C)

# Upstream checked witness, blob 3da7200fece0780a94fe16fc64ed65cf218c2930.
WORD=('0123043103543012304310356301235432135103213543123753210354301350321035630123453213410321345308403645'
      '2031235432136415023124012316301235634721354312301431235432103653012305310345301230531078012')

def regressions():
    p=[0]
    for d in WORD:p.append(p[-1]^(1<<int(d)))
    assert len(p)==192
    print('known witness 191 edges',check(p))
    rng=Random(20261215);n=0;cases=defaultdict(int)
    for _ in range(160):
        p=[0];S={0}
        while True:
            c=[p[-1]^(1<<i) for i in range(9)]
            c=[y for y in c if y not in S and sum(y^(1<<j) in S for j in range(9))==1]
            if not c:break
            y=rng.choice(c);p.append(y);S.add(y)
        for a in (p,p[:-1]):
            if len(a)>33:
                D,dup,C=check(a);cases[D]+=1;n+=1
    print('seeded Q9 path regressions',n, 'endpoint distances',sorted(cases.items()))

if __name__=='__main__':
    verify_certificate();regressions()
