# exact checks of the new results on small random cases
import random, itertools, sys
from fractions import Fraction as Fr
from math import comb
random.seed(int(sys.argv[1])); viol=0; cases=0; tight=0; worst=0
def near(ks,w,seq,M,t):
    q=Fr(0); touch=Fr(0)
    for c in itertools.product(range(len(ks)),repeat=M):
        pw=Fr(1)
        for k in c: pw*=w[k]
        for i,x in enumerate(seq):
            cnt=sum(ks[k][x] for k in c)
            if cnt==M: q+=pw; break
            if cnt>=t: break
    # E[p(x_s)^(M-t)], s = first index missed by all of first t members
    e=Fr(0); p=[sum(w[k]*ks[k][x] for k in range(len(ks))) for x in seq]
    for c in itertools.product(range(len(ks)),repeat=t):
        pw=Fr(1)
        for k in c: pw*=w[k]
        for i,x in enumerate(seq):
            if all(ks[k][x] for k in c): e+=pw*p[i]**(M-t); break
    return q,e,max(p)**(M-t)
for _ in range(1500):
    nK=random.randint(2,5); nX=random.randint(1,6); d=random.random()
    ks=[[int(random.random()<d) for _ in range(nX)] for _ in range(nK)]
    w=[random.randint(1,5) for _ in ks]; s=sum(w); w=[Fr(a,s) for a in w]
    M=random.randint(2,5); t=random.randint(1,M-1)
    q,e,r=near(ks,w,list(range(nX)),M,t); cases+=1
    if not (q<=e<=r): viol+=1
    if q==e: tight+=1
print("near-miss",cases,"violations",viol,"equal",tight)
# pair overlap bound
v=0;n=0;eq=0
for _ in range(20000):
    k=random.randint(1,4); Q=[Fr(random.choice([0,1,2,3,5,7,9,10]),10) for _ in range(k)]
    W=[random.randint(1,6) for _ in Q]; s=sum(W)
    E=lambda m:sum(a*q**m for a,q in zip(W,Q))/s
    p=E(1);c=E(2)
    if p in(0,1): continue
    rho=(c-p*p)/(p*(1-p))
    for m in range(2,8):
        n+=1; b=(rho*p+(1-p)*(p*(1-rho))**m)/(1-p+rho*p)
        if E(m)>b: v+=1
        if E(m)==b and m>2: eq+=1
print("pair",n,"violations",v,"equal m>2",eq)
# monotone in p and rho
bad=0
f=lambda p,h,m:(h*p+(1-p)*(p*(1-h))**m)/(1-p+h*p)
g=[Fr(i,20) for i in range(0,20)]
for m in range(1,9):
    for i in range(19):
        for h in g:
            bad+= f(g[i],h,m)>f(g[i+1],h,m); bad+= f(h,g[i],m)>f(h,g[i+1],m)
print("monotone failures",bad)
for M,t,r,p in[(24,12,.5,.1),(24,8,.5,.1),(24,12,.6,.1),(30,12,.5,.1)]:
    al=sum(comb(M,j)*p**j*(1-p)**(M-j) for j in range(t,M+1)); print(M,t,r,"bound",r**(M-t),"false alarm per cheat",al)
