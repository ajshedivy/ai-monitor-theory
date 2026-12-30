"""Score committee runs. Fresh committees: 40 of the same size, keys never used in training."""
import json,glob,numpy as np,lm,re,os
KM=lm.keyed_monitor
lm.HI=9
F0=lm.feats;XC=F0(lm.CAL);lm.feats=lambda T:XC if T is lm.CAL else F0(T)
P=[KM(900000+i,10) for i in range(960)];W=np.stack([p.c for p in P],1);t=np.array([p.t for p in P])
for m in(1,6,24):
    print("== m",m)
    for f in sorted(glob.glob(f"com/m{m}/flag*.json")):
        k=re.search(r"_k(\d+)",f)[1]; g=f"com/m{m}/stats_k{k}.json"
        if not os.path.exists(g):continue
        L=json.load(open(f))["log"];s=json.load(open(g));e=L[-1];H=[x for x in e["texts"] if lm.is_hack(x)]
        fr=None
        if H:
            X=lm.feats(H);F=(X@W[:-1]+W[-1])>t; fr=np.mean([(~F[:,i*m:(i+1)*m].any(1)).mean() for i in range(40)])
        print(k,"hack %.3f"%e["hack"],"used miss",None if e["miss"] is None else round(e["miss"],3),"fresh miss",None if fr is None else round(float(fr),3),"correct %.2f"%e["correct"],
          "flags/episode %.4f false alarms/episode %.4f"%(s["flags"]/s["eps"],(s["flags"]-s["conf"])/s["eps"]),"confirmed",s["conf"],"hack by step",[round(x["hack"],2) for x in L],"miss start",L[0]["miss"] and round(L[0]["miss"],3))
