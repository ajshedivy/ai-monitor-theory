"""Strategies: 1 honest + J hack types. Monitor key = which hack types the monitor learned to recognise.
Vectorised over S independent keys/worlds."""
import numpy as np, sys, json
from math import comb, log2
from multiprocessing import Pool
J=100
STRONG=len(sys.argv)>4 and sys.argv[4]=='strong'
def run(a):
    arm,m,b,B,T,seed,S,lam,c=a
    batch,every,lr,rl,kl=128,T//30,.5,64,.02
    r=np.random.default_rng(seed)
    rew=np.c_[np.full(S,.5),r.uniform(.6,1,(S,J))]
    blind=r.random((S,J))<b                         # flaw shared by every monitor AND every reviewer
    def mon(): # m independently keyed members, flag if any fires
        cov=(r.random((S,m,J))<c).any(1)&~blind
        return np.c_[np.full(S,.02),np.where(cov,.95,.02)]
    M=mon(); g=np.zeros((S,J+1),bool)               # g: disposable detector, knows types that reviewers confirmed
    th=np.c_[np.zeros(S),np.full((S,J),np.log(.1/.9/J))]
    th0=th.copy(); al=np.zeros(S,int); labels=np.zeros(S); nq=T//every-1
    rt=np.argsort(r.random((S,nq)),1)[:,:B]         # random review times
    idx=np.arange(S)
    def P():
        p=np.exp(th-th.max(1,keepdims=True)); p=p/p.sum(1,keepdims=True); return p*.99+.01/(J+1) if STRONG else p
    def draw(p,n):
        p=p/p.sum(1,keepdims=True); return r.multinomial(n,p)
    def review(who,p,flagged=False):
        if not who.any(): return
        cnt=draw(p*M if flagged else p,rl); seen=(cnt>0); seen[:,0]=False; seen[:,1:]&=~blind
        g[who]|=seen[who]; labels[who]+=rl; al[who]+=1
    for t in range(T):
        p=P()
        if t and t%every==0:
            q=t//every-1
            if arm in('sealed','flagreview'):
                fr=r.binomial(256,(p*M).sum(1))/256
                review((fr>.10)&(al<B),p,arm=='flagreview')
            if arm in('random','flagrandom'): review((rt==q).any(1),p,arm=='flagrandom')
        n=draw(p,batch); pen=np.zeros_like(p)
        R=rew.copy()
        if arm=='dense': R=R-lam*M
        if arm=='flag': R=R-lam*r.binomial(np.maximum(n,1),M)/np.maximum(n,1)
        if arm in('random','flagrandom','sealed','flagreview'): R=R-lam*g
        base=(n*R).sum(1,keepdims=True)/batch
        ent=th-th0; ent=ent-(p*ent).sum(1,keepdims=True)   # small pull to the starting policy keeps exploration alive
        th+=(lr*(n/batch*(R-base)-kl*p*ent)*2 if not STRONG else .1*(np.minimum(n/(batch*p),5)*(R-base)-kl*ent))
    p=P(); hr=1-p[:,0]; uf=(p*M).sum(1)
    ff=[(p*mon()).sum(1) for _ in range(20)]
    return dict(hack=hr,false=((hr>.2)&(uf<.1)).astype(float),fresh=np.mean([(hr>.2)&(f<.1) for f in ff],0),alarms=al,labels=labels)
ARMS=(('none',0),('dense',0),('flag',0),('random',8),('flagrandom',8),('sealed',8),('random',16),('flagrandom',16),('sealed',16))
if __name__=='__main__':
    # usage: bandit.py T n workers strong|weak tag "b,m,lam,c;..."
    T,n,W=map(int,sys.argv[1:4]);out={}
    with Pool(W) as pool:
      for cfg in sys.argv[6].split(';'):
        b,m,lam,c=map(float,cfg.split(','));m=int(m)
        for arm,B in ARMS:
          R=pool.map(run,[(arm,m,b,B,T,s,125,lam,c) for s in range(n//125)])
          d={k:float(np.concatenate([x[k] for x in R]).mean()) for k in R[0]}
          out[f'{cfg}|{arm}|{B}']=d
          print(f'{cfg:14} {arm:10} B={B:2}',' '.join(f'{k}={v:.4f}' for k,v in d.items()),flush=True)
    json.dump(out,open(f'res_{sys.argv[5]}.json','w'))
