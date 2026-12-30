import itertools
from fractions import Fraction as F
# t=2: lines of the affine plane F_q^2 ; t=1: single points
for q in (3,5,7):
    pts=[(a,b) for a in range(q) for b in range(q)]
    lines=[frozenset((x,(m*x+c)%q) for x in range(q)) for m in range(q) for c in range(q)]+[frozenset((c,y) for y in range(q)) for c in range(q)]
    M=3;t=2;hit=0
    for c in itertools.product(pts,repeat=M):
        for L in lines:
            n=sum(p in L for p in c)
            if n==M: hit+=1;break
            if n>=t: break
    print(q,"q*",float(F(hit,len(pts)**M)),"bound",1/q)
