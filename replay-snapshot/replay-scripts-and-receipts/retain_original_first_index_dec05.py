"""Freeze the verified zero-index lookup of the original closed first-ball certificate."""
from hashlib import sha256
import json
from pathlib import Path
import re

from bind_current_first_ball_and_tao import joint, t

repo=t.parent/"mub6-fourier-sc175-20261204"
notes=repo/"pursuits/mub6/notes"
module=Path("MUB6Joint/Mixed/FirstInstalled")
name="MUB6Joint.CertifiedFirstSeed"
job="global-supplies-the-proved-first-ball-as-fourier-anchor"
mark,log=(t/(job+suffix) for suffix in (".exit",".log"))
assert mark.read_text().strip()=="0" and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
def read(p): return json.loads(p.read_bytes())
def digest(p): return sha256(p.read_bytes()).hexdigest()
obj=joint/".lake/build/lib/lean"/module.with_suffix(".olean")
src=joint/module.with_suffix(".lean")
trace=read(obj.with_suffix(".trace"))
assert not trace["synthetic"] and any(Path(p)==src for p,_ in trace["inputs"])
setup=read(joint/".lake/build/ir"/module.with_suffix(".setup.json"))["importArts"]
actual=Path(setup[name][0][0])
old=read(notes/"seed0-certified-first-ball-kernel.json")
assert digest(actual)==old["olean_sha256"]
pin,=[row["rev"] for row in read(joint/"lake-manifest.json")["packages"] if row["name"]=="Qatlib"]
assert pin==old["qatlib_revision"]
full=" ".join(entry["message"] for entry in trace["log"])
theorems={}
for suffix in ("rows_zero","greatest_from_first"):
    theorem=f"MUB6Joint.MixedFirst.{suffix}"
    m=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",full)
    assert m
    used=[x.strip() for x in m[1].split(",")]
    assert set(used)=={"propext","Classical.choice","Quot.sound"}
    theorems[theorem]=used
source=src.read_text()
assert "rows tail 0 = Mixed.SeedBallCert.ofOriginal CertifiedFirstSeed.certified" in source
assert "rows tail j.succ = tail j" in source
assert "anchored_maximum CertifiedFirstSeed.certified CertifiedFirstSeed.radius_nonneg" in source
receipt={"source_seed":0,"scope":"Install the physical first ball at original index zero, keep successor positions, and anchor the maximum theorem with it.",
         "qatlib_revision":pin,"lean_toolchain":(joint/"lean-toolchain").read_text().strip(),
         "source_sha256":digest(src),"olean_sha256":digest(obj),"trace_sha256":digest(obj.with_suffix(".trace")),
         "actual_imported_first_ball_olean_sha256":digest(actual),"theorems":theorems,
         "remaining_fields":["original 2774 successor certificates","edge ball","seed and edge boundary covers","Tao exclusion"]}
(notes/"seed0-original-index-global-consumer.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("retained",list(theorems))
