"""Independent q-first exact verifier for S009; no numerical solver."""
from itertools import combinations_with_replacement
from collections import Counter
from math import comb

Y = (6628, -2136, -1178, -906, 136)
E = {(1,2):38,(1,3):-234,(1,4):-476,(1,5):672,(1,7):1578,
     (2,3):-272,(2,4):-544,(2,5):-506,(3,4):-272,(3,5):-544,
     (3,6):-506,(3,7):-468,(3,8):-800,(4,5):-272,(4,6):-544,
     (4,7):-136,(4,8):-408}
J = {(2,6):408,(3,2):160,(3,9):86,(7,5):33,(8,3):370}
counts, minima = Counter(), {}
for r in range(1,10):
    for K in combinations_with_replacement(range(1,10),r):
        if r == 1 and K == (1,):
            continue
        n = Counter(K)
        h = r-n[1]
        bounds = [(max(0,r+k-10),min(h-1,k-1) if k>1 else 0) for k in K]
        if any(a>b for a,b in bounds):
            continue
        for e in range(2):
            for q in range(max(0,8-r)+1):
                twice_t=2*(9-r)-e-r*(10-r)+sum(K)-2*q
                if twice_t%2 or not 0<=twice_t<=2*comb(h,2):
                    continue
                if not sum(a for a,b in bounds)<=twice_t<=sum(b for a,b in bounds):
                    continue
                t=twice_t//2
                if (r==2 and e==q==0) or (r==2 and e==1 and q==t==0):
                    continue
                A=int((r,e,q,t)==(2,0,1,0))
                u=int((r,e,q,t)==(2,0,1,1))
                z=int((r,e,q,t)==(2,1,0,1))
                if (u and K not in ((2,4),(3,3))) or (z and K!=(2,3)):
                    continue
                b33=u*int(K==(3,3))
                pure=int((r,e,q,t)==(3,0,0,0))
                isolated=9-r if q==0 else max(0,8-r-q)
                cap={3:1,4:2,5:5}.get(isolated,0) if 4<=r<=6 else 0
                moments=(1,r,e,q,(r-2)*(r-3)-t)
                rhs=sum(a*b for a,b in zip(Y,moments))
                rhs+=sum((E.get((r,k),0) if r<k else -E.get((k,r),0)) for k in K)
                rhs-=280*(b33-(min(t,n[3]//2) if r>=7 else 0))
                rhs-=272*(z-(min(t,n[2],2*n[3]) if r>=8 else 0))
                rhs-=265*(2*u+z-(min(2*t,n[2]+n[3]+n[4]) if r>=7 else 0))
                rhs-=70*(4*b33+z-(2*n[3] if r>=7 else 0))
                rhs-=1450*A
                c=int(r==2 and t==1 and n[2]>0 and max(K)>=7)
                rhs-=323*((u+z)*int(n[2]>0)-c)
                for (a,b),weight in J.items():
                    if r==a and n[b]:
                        other=h-n[b]
                        rhs-=weight*max(0,t-comb(other,2),2*t-other*(h-1),n[b]*max(0,r+b-10))
                    if r==b and n[a]:
                        rhs+=weight*min(2*t,n[a]*(h-1),n[a]*(a-1),t+comb(n[a],2))
                gap=220*(pure-cap)-rhs
                assert gap>=0,(r,K,e,q,t,gap)
                counts[r]+=1
                minima[r]=min(minima.get(r,gap),gap)
assert list(counts.values())==[7,67,334,978,2229,4370,7300,8383,7786]
assert list(minima.values())==[0,0,0,0,620,1300,0,0,1795]
assert sum(counts.values())==31454
lower=sum(a*b for a,b in zip(Y,(270,734,16,240,172)))-1450*2
assert lower==5940 and lower>440
print(dict(count=sum(counts.values()),counts=list(counts.values()),min_gaps=list(minima.values()),lower=lower,upper=440,margin=lower-440))
