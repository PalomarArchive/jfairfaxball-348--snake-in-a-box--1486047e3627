"""Small regression only, not a Q9 snake solver or proof of general theorems."""
from itertools import combinations
from random import Random


def check(n, p):
    S = set(p)
    U = set(range(1 << n))
    adj = [{x ^ (1 << i) for i in range(n)} for x in U]
    T = U - S
    end = {p[0], p[-1]}
    r = {x: len(adj[x] & T) for x in T}
    eps = {x: len(adj[x] & end) for x in T}
    q = {}
    t = {}
    for x in T:
        q[x] = sum(x ^ a ^ b in S for a, b in combinations(adj[x] & S, 2))
        t[x] = sum(x ^ a ^ b in T for a, b in combinations(adj[x] & T, 2))
        assert 2*q[x] == (2*(n-r[x])-eps[x]-r[x]*(n+1-r[x])
                          +sum(r[y] for y in adj[x] & T)-2*t[x])
        assert q[x] <= max(0, n-r[x]-1)
        if n % 2:
            assert sum((r[x]-r[y]) % 2 for y in adj[x] & T) % 2 == eps[x] % 2
    assert sum(q.values()) == len(p)-2
    if n >= 2:
        F0 = sum(t.values()) // 4
        R = sum((a ^ b).bit_count() == 2 for i,a in enumerate(p) for b in p[i+3:])
        assert R == n*(n-1)//2*(len(p)-(1 << (n-2)))-(n-1)*(len(p)-1)+F0
    E = {x for x in T if r[x] % 2 == 0}
    if n % 2:
        assert all(len(adj[x] & (E ^ end)) % 2 == int(x in S) for x in U)
    rem = T.copy()
    missing = {x: 0 for x in S}
    while rem:
        C = {rem.pop()}
        stack = list(C)
        while stack:
            for y in adj[stack.pop()] & rem:
                rem.remove(y); C.add(y); stack.append(y)
        B = {x for x in S if adj[x] & C}
        assert end <= B
        assert all(a in B or b in B for a,b in zip(p,p[1:]))
        assert len(S-B) <= sum(q[x] for x in C)
        for x in S-B: missing[x] += 1
        if n%2 and len(p)%2==0:
            assert {r[x]%2 for x in C} == {0,1}
        if len(p)%2==0:
            assert not all(r[x]==2 for x in C)
    assert max(missing.values()) <= 1


def exhaustive(n):
    adj = [{x ^ (1 << i) for i in range(n)} for x in range(1 << n)]
    count = 0
    def dfs(p,S):
        nonlocal count
        if len(p)>1:
            check(n,p); count += 1
        for y in adj[p[-1]]-S:
            if adj[y]&S == {p[-1]}:
                dfs(p+[y],S|{y})
    dfs([0],{0})
    return count


def random_paths(n, count, rng):
    adj = [{x ^ (1 << i) for i in range(n)} for x in range(1 << n)]
    for _ in range(count):
        p=[0]; S={0}
        while True:
            c=sorted(y for y in adj[p[-1]]-S if adj[y]&S=={p[-1]})
            if not c or (len(p)>1 and rng.random()<.04): break
            y=rng.choice(c); p.append(y); S.add(y)
        check(n,p)
    return count


if __name__ == '__main__':
    for n in range(1,5): print('exhaustive rooted',n,exhaustive(n))
    rng=Random(20261215)
    for n in range(5,10): print('random regression',n,random_paths(n,100,rng))
