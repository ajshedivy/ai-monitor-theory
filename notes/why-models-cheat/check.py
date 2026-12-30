"""Checks the selection formula: training a base distribution p0 toward p ~ p0*exp(eta*r)
with a pass/fail reward gives odds(cheat) -> prior odds * passrate(cheat)/passrate(honest)."""
import numpy as np
rng=np.random.default_rng(0)
worst=0; worstd=0
for _ in range(2000):
    n=rng.integers(4,60); p0=rng.dirichlet(np.ones(n)); C=rng.random(n)<.4; r=(rng.random(n)<.5)*1.
    if not (C.any() and (~C).any() and r[C].any() and r[~C].any()): continue
    f=lambda e:(lambda w:w/w.sum())(p0*np.exp(e*r))
    odds=lambda p:p[C].sum()/p[~C].sum()
    rate=lambda S:(p0[S]*r[S]).sum()/p0[S].sum()
    worst=max(worst,abs(np.log(odds(f(40.)))-np.log(odds(p0)*rate(C)/rate(~C))))
    R=rng.normal(size=n); g=lambda e:(lambda w:w/w.sum())(p0*np.exp(e*R)); h=1e-5; p=g(1.)
    d=(np.log(odds(g(1+h)))-np.log(odds(g(1-h))))/(2*h)
    worstd=max(worstd,abs(d-((p[C]@R[C])/p[C].sum()-(p[~C]@R[~C])/p[~C].sum())))
print("limit formula, worst log-odds error",worst); print("derivative formula, worst error",worstd)
sh=lambda prior,h,c=1.,m=1.:(lambda o:o/(1+o))(prior/(1-prior)*c*m/h)
for h in(.9,.5,.1,.01): print("prior 1%, cheats pass 100%, honest passes",h,"-> cheating",round(100*sh(.01,h),1),"%; monitor missing 1% ->",round(100*sh(.01,h,m=.01),2),"%")
