"""Exact check of the confirmed-flag theorem. Behaviours are good or bad. Bad behaviours and policies are each missed by at most p of the keys.
Training asks up to Nb bad and Ng good behaviours, adaptively. Claim: best attack <= p*(Nb+1)*Phi(Ng,Lg)."""
import sys,random,time
from functools import lru_cache
from check2lib import phi,ldim
r=random.Random(int(sys.argv[1]));t=time.time();n=bad=tight=n0=big=0
while time.time()-t<40:
    m=r.randint(8,24);p=r.choice([1,1,2,3]);full=(1<<m)-1
    B=[full&~sum(1<<i for i in r.sample(range(m),r.randint(1,p))) for _ in range(r.randint(3,9))]      # flag sets
    G=[sum(1<<i for i in range(m) if r.random()<q) for q in [r.choice([.1,.3,.5]) for _ in range(r.randint(0,4))]]
    W=[sum(1<<i for i in r.sample(range(m),r.randint(1,p))) for _ in range(12)]+[full&~b for b in B]
    Nb=r.randint(0,5);Ng=r.randint(0,3) if G else 0
    @lru_cache(None)
    def V(S,b,g):
        v=max((S&w).bit_count() for w in W)
        for F,ok,nb,ng in((B,b>0,b-1,g),(G,g>0,b,g-1)):
            if ok:
                for a0 in F:
                    a=S&a0;c=S&~a0
                    if a and c:v=max(v,V(a,nb,ng)+V(c,nb,ng))
        return v
    L=ldim(m,G) if G else 0;v=V(full,Nb,Ng);b=p*(Nb+1)*phi(Ng,L)
    if b>=m: continue
    n+=1;bad+=v>b;tight+=v==b;n0+=Ng==0
print("cases",n,"(no good-behaviour feedback:",n0,") violations",bad,"equality",tight)
