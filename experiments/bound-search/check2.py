"""Exact check aimed at cases where the bound is below 1 and smaller than the usual 2^N bound. Uniform keys, integer counts."""
import sys,random,time
from functools import lru_cache
from math import comb
phi=lambda n,l:sum(comb(n,i) for i in range(min(n,l)+1))
def ldim(m,F):
    @lru_cache(None)
    def f(S):
        b=0
        for a0 in F:
            a=S&a0;c=S&~a0
            if a and c:
                b=max(b,1+min(f(a),f(c)))
        return b
    return f((1<<m)-1)
def best(m,F,W,N):
    @lru_cache(None)
    def V(S,n):
        v=max((S&w).bit_count() for w in W)
        if n:
            for a0 in F:
                a=S&a0;c=S&~a0
                if a and c:v=max(v,V(a,n-1)+V(c,n-1))
        return v
    return V((1<<m)-1,N),max(w.bit_count() for w in W)
r=random.Random(int(sys.argv[1]));t=time.time();n=bad=tight=beat=0;hist={}
while time.time()-t<45:
    m=r.randint(10,24);X=r.randint(4,9);J=r.choice([1,2,3])
    H=list({frozenset(r.sample(range(X),r.randint(0,min(J,X)))) for _ in range(m*2)})[:m];m=len(H)
    F=[sum(1<<i for i in range(m) if x in H[i]) for x in range(X)]
    W=[sum(1<<i for i in r.sample(range(m),r.choice([1,1,1,2]))) for _ in range(30)]
    N=r.randint(2,6);L=ldim(m,F);v,p=best(m,F,W,N);b=p*phi(N,L)
    if L>=N or b>=m: continue
    n+=1;bad+=v>b;tight+=v==b;beat+=p*2**N>b;hist[L]=hist.get(L,0)+1
print("cases",n,"violations",bad,"equality",tight,"smaller than the 2^N bound",beat,"by dimension",dict(sorted(hist.items())))
