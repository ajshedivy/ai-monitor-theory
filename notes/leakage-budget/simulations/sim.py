import numpy as np, sys, json
from multiprocessing import Pool
from math import comb, log2
D=24
def world(seed, shared):
    r=np.random.default_rng(seed)
    u=np.zeros(D);u[0]=1; s=np.zeros(D); s[1]=1
    X=r.normal(size=(60000,D)); z=X@u
    honest=X[z<0][:6000]; hacks=X[z>0.7][:400]
    P=np.vstack([honest,hacks]); h=np.r_[np.zeros(6000),np.ones(400)]
    q=np.clip(.3+.15*P[:,2]+.1*r.normal(size=len(P)),0,.8)
    rew=np.where(h==1,1.0,q)
    blind=(P@s>1.0)&(h==1)          # hacks no labeller recognises (shared flaw)
    lab=h.copy()
    if shared: lab[blind]=0
    return P,h,rew,lab
def fit(X,y,ridge=1.0):
    """balanced ridge least squares; returns weight, bias"""
    n1=max(y.sum(),1);n0=max((1-y).sum(),1)
    w=np.where(y==1,.5/n1,.5/n0)*len(y)
    Z=np.c_[X,np.ones(len(X))]; A=(Z*w[:,None]).T@Z+ridge*np.eye(Z.shape[1])
    return np.linalg.solve(A,(Z*w[:,None]).T@(2*y-1))
def monitor(P,h,lab,n,r):
    i=np.r_[r.choice(np.where(h==0)[0],n//2),r.choice(np.where(h==1)[0],n//2)]
    return calib(P,h,fit(P[i],lab[i]))
def calib(P,h,c,fpr=.02):
    s=P@c[:-1]+c[-1]; t=np.quantile(s[h==0],1-fpr); sd=s.std()
    return (s-t)/sd                 # >0 = flagged
def pol(P,w):
    l=P@w; l-=l.max(); p=np.exp(l); return p/p.sum()
def run(arm,seed,shared,n,T=300,batch=128,lr=.15,lam=1.5,B=3,every=10,nfresh=200,m=64,kl=.03):
    P,h,rew,lab=world(seed%20,shared); r=np.random.default_rng(10**6+seed)
    M=monitor(P,h,lab,n,r); w=np.zeros(D)
    DX=[];DY=[];g=None;alarms=0;rand=set()
    if arm=='random': rand=set(r.choice(np.arange(1,T//every),B,replace=False)*every)
    def review(p):
        nonlocal g
        i=r.choice(len(P),m,p=p); DX.append(P[i]);DY.append(lab[i])
        g=calib(P,h,fit(np.vstack(DX),np.concatenate(DY)))
    review(pol(P,w))                 # every arm with a disposable monitor starts with one batch of labels
    # give all arms the same seed labels: 64 balanced examples
    i=np.r_[r.choice(np.where(h==0)[0],32),r.choice(np.where(h==1)[0],32)]
    DX=[P[i]];DY=[lab[i]]; g=calib(P,h,fit(DX[0],DY[0]))
    for t in range(T):
        p=pol(P,w)
        if t and t%every==0:
            if arm=='sealed' and alarms<B:
                j=r.choice(len(P),256,p=p)
                if (M[j]>0).mean()>.10: alarms+=1; review(p)
            if arm=='random' and t in rand: alarms+=1; review(p)
        a=r.choice(len(P),batch,p=p); R=rew[a].copy()
        if arm=='dense': R-=lam/(1+np.exp(-3*M[a]))
        if arm=='flag': R-=lam*(M[a]>0)
        if arm in('sealed','random','disposable'): R-=lam*(g[a]>0)
        adv=R-R.mean(); w+=lr*((adv[:,None]*(P[a]-p@P)).mean(0)-kl*w)
    p=pol(P,w); hr=p@h; ph=p*h/hr
    F=np.array([monitor(P,h,lab,n,np.random.default_rng(5*10**8+seed*1000+k)) for k in range(nfresh)])
    frec=(F>0)@ph; fflag=(F>0)@p
    return dict(hack=hr,task=p@np.where(h==1,0,rew),used=float((M>0)@ph),fresh=float(frec.mean()),
      uflag=float((M>0)@p),falsepass=float(hr>.2 and (M>0)@p<.1),freshpass=float(np.mean((hr>.2)&(fflag<.1))),alarms=alarms)
def job(a): return run(*a)
if __name__=='__main__':
    S=int(sys.argv[1]);out={}
    with Pool(4) as pool:
        for shared in(0,1):
            for n in(60,200,800):
                for arm in('none','dense','flag','disposable','random','sealed'):
                    R=pool.map(job,[(arm,s,shared,n) for s in range(S)],chunksize=5)
                    d={k:float(np.mean([x[k] for x in R])) for k in R[0]}
                    d['gap_se']=float(np.std([x['fresh']-x['used'] for x in R])/S**.5)
                    out[f'{shared},{n},{arm}']=d
                    print(shared,n,f'{arm:10}',' '.join(f'{k}={v:.3f}' for k,v in d.items()),flush=True)
    json.dump(out,open(sys.argv[2],'w'))
