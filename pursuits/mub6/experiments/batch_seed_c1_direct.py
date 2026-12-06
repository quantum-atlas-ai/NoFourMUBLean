"""Replay a disjoint seed range, generate tight C1 packets and independently verify.

Exact packet arithmetic is not a Lean proof. A scalar rejection is a useful
result, not a certified ball. All outputs are scoped to the selected range.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from capture_seed_c1_bundle import generate
from check_seed_atlas_cap_rows import ATLAS
from cover_seed_atlas_spheres import load_cert
from preflight_seed_c1_direct import packet, encode
from verify_seed_c1_direct_packet import load_verify


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def atomic(p, data):
    tmp=p.with_name(p.name+".tmp")
    tmp.write_bytes(data)
    tmp.replace(p)


def run(checkout, basis, out, start, stop):
    atlas=load_cert(ATLAS)
    out.mkdir(parents=True,exist_ok=True)
    rows=[]
    for i in range(start,stop):
        b=out/f"Seed{i:04}C1Bundle.json.gz"
        p=out/f"Seed{i:04}DirectTightPacket.json.gz"
        receipt=out/f"Seed{i:04}Receipt.json"
        try:
            if receipt.exists():
                r=json.loads(receipt.read_text())
                if (r["bundle_sha256"]!=sha(b) or r["packet_sha256"]!=sha(p)):
                    raise ValueError("existing receipt hash mismatch")
                passed=load_verify(p,b,basis,ATLAS)
                if r["scalar_passes"]!=passed:
                    raise ValueError("existing receipt scalar classification mismatch")
            else:
                if not b.exists():
                    generate(checkout,i,out,atlas=atlas)
                v=packet(b,basis,box_scale=4096,inverse_grid=100)
                atomic(p,gzip.compress((json.dumps(v,default=encode,sort_keys=True)+"\n").encode(),mtime=0))
                passed=load_verify(p,b,basis,ATLAS)
                r={"seed":i,"bundle_sha256":sha(b),"packet_sha256":sha(p),
                   "scalar_passes":passed,"scope":"exact arithmetic only; not Lean",
                   "W":str(v["lower"]["W"]),"direct":json.loads(json.dumps(v["direct"],default=encode))}
                atomic(receipt,(json.dumps(r,indent=2)+"\n").encode())
            if r["seed"]!=i:
                raise ValueError("existing receipt seed mismatch")
            rows.append(r)
            print("verified",i,"scalar passes",passed,flush=True)
        except (ValueError,ArithmeticError,KeyError) as e:
            # Keep uncovered seeds visible, and continue independent seeds.
            rows.append({"seed":i,"error":str(e)})
            print("unverified",i,str(e),flush=True)
        atomic(out/f"Range{start:04}-{stop:04}.json",
               (json.dumps({"start":start,"stop_exclusive":stop,"rows":rows},indent=2)+"\n").encode())
    return not any("error" in r for r in rows)


if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for n in ("checkout","basis","out"):a.add_argument(n,type=Path)
    a.add_argument("--start",type=int,required=True)
    a.add_argument("--stop",type=int,required=True)
    v=a.parse_args()
    if not 0<=v.start<v.stop<=2775:a.error("invalid half-open seed range")
    raise SystemExit(0 if run(v.checkout.resolve(),v.basis.resolve(),v.out.resolve(),v.start,v.stop) else 1)
