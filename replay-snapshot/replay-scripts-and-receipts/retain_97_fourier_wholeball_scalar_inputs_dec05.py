"""Check every independently replayed scalar context and freeze its current Lean input."""
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

from continue_proofs_dec03 import t

repo=t.parent/"mub6-fourier-sc175-20261204"
notes=repo/"pursuits/mub6/notes"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from export_fourier_wholeball_scalar_rows import bounds, generate, published_indices
from assemble_actual_sc175_upper_join import JOINT

job="replay-97-original-wholeball-scalar-budgets"
mark, log = (t/(job+suffix) for suffix in (".exit",".log"))
assert mark.read_text().strip()=="0" and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
source=t/"fourier-97-original-scalar-replay"
known=json.loads((source/"input-sha256.json").read_bytes())
ids=published_indices()
assert list(map(int,known))==ids
rows=[]
guaranteed={}
for i in ids:
    raw=(source/f"{i}.json").read_bytes()
    assert sha256(raw).hexdigest()==known[str(i)]
    recorded=json.loads(raw)
    assert recorded["seed_index"]==i
    b=bounds(recorded)
    r=b["r"]
    gap=b["tau"]
    assert all(x>=0 for x in b.values()) and r>0 and gap>0 and b["budget"]>0
    predicted=b["u"]*r+b["beta"]*r**2/2
    L3=b["l3"]
    contraction=b["c"]*r+b["a2"]*r**2/2+b["l3a"]*r**3/6
    contraction+=(b["d"]+L3*b["x"]**2*predicted)*gap+L3*b["x"]**3*gap**2/2
    residual=b["t3"]*r**3/6+b["t4"]*r**4/24+b["l5"]*r**5/120
    phase_error=b["beta"]*r**2/2+b["x"]*gap+b["gapP"]+r*b["gapU"]
    assert contraction<1 and residual+contraction*gap<gap and phase_error<b["budget"],i
    guaranteed[i]=(contraction,(residual+contraction*gap)/gap,phase_error/b["budget"])
    rows.append(recorded)

compressed=gzip.compress((json.dumps(rows,separators=(",",":"),sort_keys=True)+"\n").encode(),mtime=0)
check_out=source/"frozen-source-witnesses.json.gz"
check_out.write_bytes(compressed)
modules=source/"regeneration"
generate(check_out,modules)
out={}
for group in range(25):
    name=f"Group{group:02}.lean"
    original=(JOINT/"MUB6Joint/Mixed/ScalarRows"/name).read_text()
    expected="module\n\n"+original.replace("import QatlibOpenQuestions.OpenQuestions.MUB6.",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.").replace(
        "set_option autoImplicit","/-! Whole-ball scalar checks at the released Fourier radii.\noq_supports: mub6\n-/\n\n@[expose] public section\nset_option autoImplicit")
    assert expected==(modules/name).read_text(),name
    out[name]=sha256(expected.encode()).hexdigest()

record={"scope":"Original scalar continuation inequalities for all 97 Fourier enclosures at their published radii. The three strict comparisons were recomputed with exact rational arithmetic.",
        "witness_gzip_sha256":sha256(compressed).hexdigest(),"source_commit":rows[0]["source_commit"],
        "source_atlas_sha256":rows[0]["source_atlas_sha256"],"original_indices":ids,
        "source_record_sha256":known,"generated_lean_source_sha256":out}
for key,j in [("contraction",0),("normalized_residual",1),("normalized_phase_error",2)]:
    seed=max(ids,key=lambda i:guaranteed[i][j])
    val=guaranteed[seed][j]
    scale=10**10
    n=(val.numerator*scale+val.denominator-1)//val.denominator
    assert n<scale
    record[key]={"maximum_seed":seed,"rational_upper_bound":f"{n}/{scale}"}
(notes/"fourier-97-wholeball-scalar-witnesses.json.gz").write_bytes(compressed)
(notes/"fourier-97-wholeball-scalar-replay.json").write_text(json.dumps(record,indent=2)+"\n")
print(len(ids),len(compressed),[(k,v) for k,v in record.items() if "normalized" in k or k=="contraction"])
