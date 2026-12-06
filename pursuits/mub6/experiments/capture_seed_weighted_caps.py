"""Replay the pinned weighted cap verifier and capture actual output-specific bounds.

The optional direct-root alternative compares the existing physical predictor
rim, the original weighted b0, and a separate coarse derivative majorant on the
chosen verified candidate tube. It is interval preflight only: original chart,
readout, side signs, derivatives and true root identification still need Lean.
"""
import argparse, hashlib, importlib.metadata, json, subprocess, sys
from pathlib import Path
from capture_atlas_center_sides import COMMIT, CODE, endpoints
from atlas_affine_transfers import read_atlas, ARCHIVE_SHA

FILES=("patches.py","caps.py","cap_weighted.py","wholeball.py","wholeball_basis.json","seedcert.py","tmarb.py")

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def capture(checkout, atlas, seed, direct_tube=None):
    if subprocess.check_output(["git","-C",str(checkout),"rev-parse","HEAD"],text=True).strip()!=COMMIT:
        raise ValueError("not the pinned original source")
    subprocess.run(["git","-C",str(checkout),"diff","--exit-code","HEAD","--",*[str(CODE/f)for f in FILES]],check=True)
    sys.path.insert(0,str(checkout/CODE))
    import patches, caps, cap_weighted, seedcert
    from flint import ctx, arb
    for m in (patches,caps,cap_weighted,seedcert):
        assert Path(m.__file__).resolve().parent==checkout/CODE
    versions={k:importlib.metadata.version(k)for k in ("numpy","python-flint")}
    assert versions=={"numpy":"2.2.6","python-flint":"0.9.0"}
    raw=read_atlas(atlas);s=raw["seeds"][seed];ball=seedcert.Ball(s)
    model=patches.model_for(ball)
    if not model:raise ValueError("original model did not certify")
    old=ctx.prec;ctx.prec=224
    try:
        rows=[];trs={}
        for i,c in enumerate(s["caps"]["caps"]):
            gi=c["group_index"];g=s["transfers"][gi]
            if g["kind"]!="T1" or not c.get("weighted_target",False):continue
            if gi not in trs:trs[gi]=patches.Transfer(model,seedcert.Ball(raw["seeds"][g["target"]]),g)
            tr=trs[gi]
            assert not tr.linear
            original=caps.check_cap(model,tr,c)
            if not original["ok"]:raise ValueError(f"original cap {i} rejected: {original}")
            wb=tr._zc_weighted_target_bounds
            cw=patches.matrix_norm(tr.AX*model["W"])
            cache=cap_weighted.cache_for(model)
            e,t,centre,delta2=caps.cap_geometry(c,model["r"])
            opposite=sorted(g["rows"])==[3,4,5] and sorted(g["cols"])==[3,4,5]
            kind="opposite" if opposite else "mixed-corner"
            result={"cap":i,"group":gi,"target":g["target"],"operation":g["g"],"rows":g["rows"],
                    "cols":g["cols"],"wind":g["wind"],"corner":kind,
                    "mode":c.get("mode","polynomial"),"weighted_target":True,
                    "original":original,"bounds":{k:endpoints(v)for k,v in wb.items()if k!="seconds"},
                    "cw":endpoints(cw),"hnorm":endpoints(tr.hnorm),"target_r":endpoints(tr.target_r),
                    "delta2":endpoints(delta2)}
            # Separate candidate direct-tube estimate. Do not silently rely on
            # an original tau if the actual C1 proof used a different tau.
            if direct_tube is not None and result["mode"]=="polynomial":
                n,d=map(int,direct_tube.split("/"));tau=arb(n)/d
                r=model["r"];u,x,beta=cache.u,cache.x,cache.beta
                k=(arb(7)/2)*cw*x*(u*r+beta*r*r/2+x*tau)
                alt=wb["b0"]+k*tau
                sval=caps.exact_number(c["s"])
                margin=tr.target_r*(1-sval.sqrt())-tr.hnorm*delta2/2-alt
                result["direct_root_candidate"]={"tau":endpoints(tau),"k":endpoints(k),
                    "T0":endpoints(alt),"margin":endpoints(margin),
                    "strict":bool(margin>0),"tau_no_larger_than_original":bool(tau<=model["tau"])}
            rows.append(result)
            print(seed,i,gi,g["target"],kind,original["target_margin_lower"],
                  result.get("direct_root_candidate",{}).get("strict"),flush=True)
        return {"scope":"original Arb interval replay and separate direct-tube proposals, not Lean or closure",
                "seed":seed,"atlas_sha256":ARCHIVE_SHA,"upstream":COMMIT,
                "code_sha256":{f:sha(checkout/CODE/f)for f in FILES},"versions":versions,
                "model":{k:endpoints(model[k])for k in ("r","tau","q","Z1","Z2")},
                "rows":rows,"count":len(rows)}
    finally:ctx.prec=old

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path);p.add_argument("atlas",type=Path);p.add_argument("out",type=Path);p.add_argument("--seed",type=int,required=True);p.add_argument("--direct-tube",help="exact n/d; comparison only")
    a=p.parse_args();r=capture(a.checkout.resolve(),a.atlas.resolve(),a.seed,a.direct_tube)
    a.out.write_text(json.dumps(r,indent=2)+"\n");print("weighted caps",r["count"],flush=True)
