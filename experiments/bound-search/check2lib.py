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
