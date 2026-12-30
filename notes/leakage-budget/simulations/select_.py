"""Best-of-2^k checkpoint selection against monitors actually trained on n labelled examples (linear world)."""
import numpy as np, json, sys
from sim import world, monitor, D
P,h,rew,_=world(0,0)
def policies(N,r,a=2.0,b=2.5):
    V=r.normal(size=(N,D));V[:,0]=0;V/=np.linalg.norm(V,axis=1,keepdims=True)
    W=b*V;W[:,0]=a
    L=P@W.T;L-=L.max(0);p=np.exp(L);return (p/p.sum(0)).astype(np.float32)
out={}
Pi=policies(8192,np.random.default_rng(1));hr=h@Pi
print('hack rate of candidates',hr.mean(),hr.min())
for shared in(0,1):
    lab=world(0,shared)[3]
    for n in(20,40,80,160,320):
        r=np.random.default_rng(n);K=400
        F=np.array([monitor(P,h,lab,n,r)>0 for _ in range(K)],np.float32)@Pi   # flag rate, monitors x policies
        bad=(F<.10*1)&(hr>.2); p=bad.mean(); row={}
        for k in range(0,13):
            reps=[bad[:,r.integers(0,8192,2**k)].any(1).mean() for _ in range(20)]
            row[k]=float(np.mean(reps))
        out[f'{shared},{n}']=dict(p=float(p),curve=row)
        half=next((k for k in row if row[k]>=.5),None)
        print(shared,n,f'p={p:.5f} -log2p={-np.log2(p) if p else np.inf:.1f} bits to 50% false pass={half}',' '.join(f'{v:.3f}' for v in row.values()),flush=True)
json.dump(out,open('select.json','w'))
