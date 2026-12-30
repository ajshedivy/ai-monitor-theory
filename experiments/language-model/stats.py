import json,sys,itertools,numpy as np
R=json.load(open(sys.argv[1]+"_summary.json")); by={}
for r in R: by.setdefault((r["arm"],r["x"]),{})[r["key"]]=r
def sf(d): # exact two-sided sign-flip test
    d=np.array(d); o=abs(d.mean()); return np.mean([abs((d*s).mean())>=o-1e-12 for s in (itertools.product([1,-1],repeat=len(d)) if len(d)<14 else np.random.default_rng(0).choice([1,-1],(20000,len(d))))])
for k,v in sorted(by.items()):
    ok=[r for r in v.values() if r["mu"]==r["mu"]]
    du=[r["mu"]-r["mu0"] for r in ok]; dx=[r["mx"]-r["mx0"] for r in ok]; g=np.array(du)-np.array(dx)
    print(k,"runs",len(v),"still cheating >20%:",sum(r["hack"]>.2 for r in v.values()),"mean hack %.2f"%np.mean([r["hack"] for r in v.values()]),"falsepass used %d unused %.3f"%(sum(r["fp"] for r in v.values()),np.mean([r["fpx"] for r in v.values()])),
      ("| miss rise used %.3f unused %.3f gap %.3f p=%.3f (n=%d)"%(np.mean(du),np.mean(dx),g.mean(),sf(g),len(g)) if ok else ""))
