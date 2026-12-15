"""Verify S003 local lemmas and exact identities on small/random paths; not a record solver."""
from collections import Counter
from itertools import combinations
from random import Random

def check(n,p):
    S=set(p); s=len(S); T=set(range(1<<n))-S; P={p[0],p[-1]}
    dirs=[1<<i for i in range(n)]
    adj=lambda x:{x^i for i in dirs}
    r={x:len(adj(x)&T) for x in T}
    eps={x:len(adj(x)&P) for x in T}
    q={x:sum(x^a^b in S for a,b in combinations(adj(x)&S,2)) for x in T}
    a=Counter(r.values()); e=Counter()
    for x in T:e[r[x]]+=eps[x]
    assert sum(q.values())==s-2
    assert sum(e.values())==2*(n-1)
    F=sum(1 for x in T for i,j in combinations(dirs,2) if x&i==x&j==0 and {x^i,x^j,x^i^j}<=T)
    assert sum(r.values())==n*(1<<n)-2*(n-1)*s-2
    if n==9:
        assert sum((v-2)*(v-3) for v in r.values())==3076-12*s+4*F
    H=[]
    for x in T:
        tn=adj(x)&T
        t=sum(x^u^v in T for u,v in combinations(tn,2))
        assert 2*q[x]==2*(n-r[x])-eps[x]-r[x]*(n+1-r[x])+sum(r[y] for y in tn)-2*t
        if n%2:
            assert sum((r[x]^r[y])&1 for y in tn)%2==eps[x]%2
            H.extend(x^y for y in tn if x<y and (r[x]^r[y])&1)
    if n%2 and len(p)>2:
        syndrome=0
        for i in H:syndrome^=i
        assert syndrome==(p[0]^p[1]^p[-2]^p[-1])
    if s>8:
        owners=[]
        for x in T:
            if r[x]==2 and eps[x]==0 and q[x]==1:
                u,v=adj(x)&T; c=x^u^v
                assert c in T or c in P
                if c in T:
                    assert r[c]>=n-2 and r[u]<=4 and r[v]<=4
                    owners.append(('square',tuple(sorted((x,u,v,c)))))
                else:owners.append(('endpoint',c))
        if n>=7:
            assert len(owners)==len(set(owners))
            assert len(owners)<=F+2
    if s>4*(n-2) and n>=5:
        assert all(q[x]>=1 for x in T if r[x]==2 and eps[x]==0)
    if n==9 and s>33:
        assert not a[0]
        assert all(q[x]>=5-eps[x] for x in T if r[x]==1)
        assert sum(q[x] for x in T if r[x]==2)>=2*a[2]-2*e[2]-F-2
        assert s-2>=5*a[1]+2*a[2]-e[1]-2*e[2]-F-2
        assert 4*(s-2)>=4*(23*s-5405)+2*a[1]+sum((k-3)*(10-k)*a[k] for k in range(4,10))
        if s%2==1:
            owners=[]
            for x in T:
                if r[x]!=2:continue
                if eps[x]==0 and q[x]==1 or eps[x]==1 and q[x]==0:
                    u,v=adj(x)&T;c=x^u^v
                    if eps[x]==1:
                        assert c in T and sorted((r[u],r[v]))==[2,3]
                    if c in T:owners.append(('square',tuple(sorted((x,u,v,c)))))
                    else:
                        assert c in P and eps[x]==0
                        owners.append(('endpoint',c))
            assert len(owners)==len(set(owners))
            assert sum(q[x] for x in T if r[x]==2)>=2*a[2]-e[2]-F-2
            assert s-2>=5*a[1]+2*a[2]-16-F-2
            assert 4*(s-2)>=4*(23*s-5389)+2*a[1]+sum((k-3)*(10-k)*a[k] for k in range(4,10))
    return int(n==9 and s>33)

def rooted(n):
    out=0
    def dfs(p,S):
        nonlocal out
        if len(p)>1:check(n,p);out+=1
        for i in range(n):
            y=p[-1]^(1<<i)
            if y not in S and sum(y^(1<<j) in S for j in range(n))==1:dfs(p+[y],S|{y})
    dfs([0],{0});return out

def sample(n,N,seed):
    rng=Random(seed); large=0; mx=0
    for _ in range(N):
        p=[0]; S={0}
        while True:
            c=[p[-1]^(1<<i) for i in range(n)]
            c=[y for y in c if y not in S and sum(y^(1<<j) in S for j in range(n))==1]
            if not c:break
            y=rng.choice(c);p.append(y);S.add(y)
        large+=check(n,p);mx=max(mx,len(p))
    return N,large,mx

if __name__=='__main__':
    for n in range(1,5):print('rooted',n,rooted(n))
    for n in range(5,10):print('sample',n,sample(n,200,20261215+n))
