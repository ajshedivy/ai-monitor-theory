"""Exact brute-force check of the reuse theorem on small random cases, using rational arithmetic.
Keys k in H (uniform or random weights). Training asks monitor k for its verdict on inputs x, adaptively, N times,
then outputs any policy. V = best possible false-pass probability over ALL adaptive strategies (dynamic programme)."""
import random, sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb
def phi(n,l): return sum(comb(n,i) for i in range(min(n,l)+1))
def ldim(H,X):
    @lru_cache(None)
    def f(S):
        if len(S)<=1: return 0
        b=0
        for x in range(X):
            a=frozenset(h for h in S if h[x]); c=S-a
            if a and c: b=max(b,1+min(f(a),f(c)))
        return b
    return f(frozenset(H))
def best(H,w,E,X,N):
    H=list(H); P=len(E[0])
    @lru_cache(None)
    def V(S,n):
        v=max(sum((w[i] for i in S if E[i][p]),Fr(0)) for p in range(P))
        if n:
            for x in range(X):
                a=frozenset(i for i in S if H[i][x]); c=S-a
                if a and c: v=max(v,V(a,n-1)+V(c,n-1))
        return v
    p=max(sum((w[i] for i in range(len(H)) if E[i][q]),Fr(0)) for q in range(P))
    return V(frozenset(range(len(H))),N),p
r=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); tight=0; nontriv=0; bad=0; beat=0
for t in range(T):
    X=r.randint(1,6); m=r.randint(2,9); H=sorted({tuple(r.random()<r.choice([.2,.5,.8]) for _ in range(X)) for _ in range(m)})
    if len(H)<2: continue
    z=[r.randint(1,5) if t%2 else 1 for _ in H]; w=[Fr(a,sum(z)) for a in z]
    if t%3: # natural event: policy = set of inputs it uses, false pass iff none is flagged
        Q=[[x for x in range(X) if r.random()<.5] or [0] for _ in range(6)]+[[x] for x in range(X)]; E=[[not any(h[x] for x in q) for q in Q] for h in H]
    else: E=[[r.random()<.25 for _ in range(8)] for _ in H]
    N=r.randint(1,5); v,p=best(H,w,E,X,N); L=ldim(H,X); b=p*phi(N,L)
    bad+= v>min(b,1); tight+= v==b; nontriv+= b<1; beat+= phi(N,L)<2**N and b<1
if T: print(f"seed {sys.argv[1]}: cases {T} violations {bad} bound below 1: {nontriv} equality: {tight} strictly better than 2^N and below 1: {beat}")
if sys.argv[1]=="0" and T:
    # tight family: L blocks of M cheats, key hides one cheat per block; policy uses one cheat from each block
    import itertools
    for M,L in((6,1),(4,2)):
        K=list(itertools.product(range(M),repeat=L)); H=[tuple(j!=k[b] for b in range(L) for j in range(M)) for k in K]
        E=[[k==q for q in K] for k in K]; w=[Fr(1,len(K))]*len(K)
        for N in range(0,(4 if L==2 else 6)):
            v,p=best(H,w,E,M*L,N); print(f"M={M} L={ldim(H,M*L) if N==0 else L} N={N} best={v} p*={p} bound={min(1,p*phi(N,L))}")
