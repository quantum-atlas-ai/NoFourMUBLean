"""Pack resumable center-only per-record captures in source order and bind every line."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert


def line(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")


def write_single(path, value):
    with path.open("wb") as stream, gzip.GzipFile(fileobj=stream,filename="",mode="wb",mtime=0) as archive:
        archive.write(line(value))


def pack(folder, bundle, manifest):
    atlas=load_cert(ATLAS)
    expected={"numpy":"2.2.6","python-flint":"0.9.0"}
    entries=[]
    missing=[]
    high=0
    orientation_counts={}
    positive_ranges=[]
    with bundle.open("wb") as stream, gzip.GzipFile(fileobj=stream,filename="",mode="wb",mtime=0) as archive:
        for i,row in enumerate(atlas["seeds"]):
            source=folder/f"seed-{i:04d}.json.gz"
            if not source.is_file():
                missing.append(i)
                continue
            raw=gzip.decompress(source.read_bytes())
            data=json.loads(raw)
            rec=data["record"]
            if (data["seed"]!=i or rec["seed_index"]!=i or rec.get("scope")!="original_center_sides_only"
                    or rec["source_atlas_sha256"]!=EXPECTED_SHA256 or rec["upstream_commit"]!=COMMIT
                    or rec["source_theta0_hex"]!=row["theta0"] or rec["source_orientation"]!=row["o"]
                    or rec["source_n_hex"]!=row["n"] or rec["versions"]!=expected or rec["arb_prec_bits"]!=224):
                raise ValueError(f"record {i} differs from source identity")
            tests=data["numerical_checks"]
            if ([r["side"] for r in tests]!=["horizontal","vertical"] or
                 [r["orientation"] for r in tests]!=[row["o"],-row["o"]] or
                 any(t["jacobian_entries"]!=36 or t["f_rows"]!=6 or t["j_min_margin"][0]<0 or
                     t["f_min_margin"][0]<0 for t in tests)):
                raise ValueError(f"record {i} has incomplete predicate results")
            if raw!=line(data):
                raise ValueError(f"record {i} does not use canonical JSON")
            archive.write(raw)
            entries.append([i,hashlib.sha256(raw).hexdigest()])
            o=str(row["o"])
            orientation_counts[o]=orientation_counts.get(o,0)+1
            positive_ranges.append((tests[0]["signature_hundredths_outer"],i))
            high=max(high,len(raw))
    digest=hashlib.sha256(bundle.read_bytes()).hexdigest()
    summary={"format":"original-center-lines-v1","upstream_commit":COMMIT,"original_atlas_sha256":EXPECTED_SHA256,
             "scope":"external per-record replay of center roots, residual/Jacobian interval arithmetic and orientation",
             "bundle_sha256":digest,"orientation_counts":orientation_counts,"records":len(entries),"missing":missing,"max_line_bytes":high,
             "horizontal_sides":len(entries),"vertical_sides":len(entries),"f_rows":12*len(entries),
             "jacobian_entries":72*len(entries),"record_line_sha256":entries}
    if positive_ranges and set(orientation_counts)=={"1"}:
        summary["minimum_horizontal_signature_lower_hundredths"]=min((r[0],i) for r,i in positive_ranges)
        summary["maximum_horizontal_signature_upper_hundredths"]=max((r[1],i) for r,i in positive_ranges)
    write_single(manifest,summary)
    return summary


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("bundle",type=Path)
    p.add_argument("manifest",type=Path)
    a=p.parse_args()
    summary=pack(a.folder,a.bundle,a.manifest)
    print({k:v for k,v in summary.items() if k not in ("missing","record_line_sha256")})
    print("missing",len(summary["missing"]))
