"""Join original per-side root theorems only after checking all generated input bytes."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from assemble_phase_atlas_polar import chooser
from export_atlas_center_records import CONSUMER

BASE = "QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch"
NS = "QatlibOpenQuestions.MUB6.SeedAtlas.AllCenters"
TRIG = "QatlibOpenQuestions.MUB6.SeedAtlas.Trig"


def lean_file(path, imports, declarations):
    content = ("module\n\n"+"\n".join("public import "+x for x in imports)
               +"\n\n@[expose] public section\nset_option maxHeartbeats 8000000\n"
               +"set_option maxRecDepth 100000\n\nnamespace "+NS+"\n\n"
               +"open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas.Center\n"
               +"open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation Metric\n\n"
               +"\n\n".join(declarations)+"\n\nend "+NS+"\n")
    path.write_text(content)


def assemble(root, inventory, receipt=None):
    rows=json.load(gzip.open(inventory))["records"]
    if [row[0] for row in rows]!=list(range(2775)):
        raise ValueError("global collection requires all 2775 original seed inputs")
    for i,size,expected in rows:
        raw=(root/f"Record{i:04d}.lean").read_bytes()
        if len(raw)!=size or hashlib.sha256(raw).hexdigest()!=expected:
            raise ValueError(f"original-input module mismatch for {i}")
    common=root/"Collection"
    common.mkdir(exist_ok=True)
    lean_file(common/"Family.lean",[CONSUMER],["""structure SourceSide where
  c : Side
  theta : Fin 4 → ℚ
  center : Fin 6 → ℚ
  positive : Bool""","""def SourceSide.HasOrientedRoot (s : SourceSide) : Prop :=
  ∃! z, z ∈ closedBall (rationalPoint s.center) s.c.ε ∧ equations (rationalPoint s.theta) z = 0 ∧
    (sideMatrix (phase z)).det ≠ 0 ∧
    (if s.positive then 0 < (signature (sideMatrix (phase z))).im
     else (signature (sideMatrix (phase z))).im < 0)""",
       """def SourceSide.OrientationOnBox (s : SourceSide) : Prop :=
  ∀ z ∈ closedBall (rationalPoint s.center) s.c.ε,
    (sideMatrix (phase z)).det ≠ 0 ∧
    (if s.positive then 0 < (signature (sideMatrix (phase z))).im
     else (signature (sideMatrix (phase z))).im < 0)""",
       """def SourceSide.HasUniqueZero (s : SourceSide) : Prop :=
  ∃! z, z ∈ closedBall (rationalPoint s.center) s.c.ε ∧ equations (rationalPoint s.theta) z = 0""",
       "abbrev CertifiedSide := {s : SourceSide // s.HasOrientedRoot ∧ s.OrientationOnBox}",
       """theorem CertifiedSide.uniqueZero (a : CertifiedSide) : a.val.HasUniqueZero := by
  obtain ⟨z, hz, hu⟩ := a.property.1
  exact ⟨z,⟨hz.1,hz.2.1⟩, fun w hw => hu w ⟨hw.1,hw.2,a.property.2 w hw.1⟩⟩"""])
    groups=[]
    for begin in range(0,len(rows),64):
        keys=[f"Record{i:04d}" for i in range(begin,min(begin+64,len(rows)))]
        values=[]
        for key in keys:
            prefix=TRIG+"."+key+"."
            def pick(side,sign):
                data=", ".join((prefix+side,prefix+side+"Theta",prefix+side+"Center",sign))
                tube=(f"orientation_in_ball {prefix}{side} {prefix}{side}Side {prefix}{side}Center {sign} "
                      "(by decide +kernel) (by decide +kernel)")
                return f"⟨⟨{data}⟩, {prefix}{side}_oriented_root, {tube}⟩"
            values.append("(if vertical then "+pick("vertical","false")+" else "+pick("horizontal","true")+")")
        name=f"Group{begin//64:02d}"
        groups.append(name)
        lean_file(common/(name+".lean"),[BASE+".Collection.Family"]+[BASE+"."+key for key in keys],
                  [f"def {name} (i : ℕ) (vertical : Bool) : CertifiedSide :=\n  "+chooser(begin,values)])
    lean_file(root/"AllOriginalCenters.lean",[BASE+".Collection."+group for group in groups],
              ["""def bySourceIndex (k : Fin 2775) (vertical : Bool) : CertifiedSide :=
  let i := k.val/64
  """+chooser(0,[g+" k.val vertical" for g in groups]),
               """/-- Every recorded side of every published seed has its own exact oriented root. -/
theorem all_oriented_center_roots (k : Fin 2775) (vertical : Bool) :
    (bySourceIndex k vertical).val.HasOrientedRoot := (bySourceIndex k vertical).property.1""",
               """theorem all_center_unique_zeros (k : Fin 2775) (vertical : Bool) :
    (bySourceIndex k vertical).val.HasUniqueZero := (bySourceIndex k vertical).uniqueZero""",
               "#print axioms all_oriented_center_roots", "#print axioms all_center_unique_zeros"])

    if receipt:
        paths=sorted(common.glob("*.lean"))+[root/"AllOriginalCenters.lean"]
        files=[]
        for path in paths:
            raw=path.read_bytes()
            files.append([str(path.relative_to(root)),len(raw),hashlib.sha256(raw).hexdigest()])
        report={"record_inventory_sha256":hashlib.sha256(inventory.read_bytes()).hexdigest(),
                "collection_sources":files,"records":len(rows),"sides":2*len(rows),
                "all_lean_files":len(rows)+len(files),"all_lean_bytes":sum(r[1] for r in rows+files)}
        data=(json.dumps(report,sort_keys=True,separators=(",",":"))+"\n").encode()
        with receipt.open("wb") as out,gzip.GzipFile(filename="",fileobj=out,mode="wb",mtime=0) as archive:
            archive.write(data)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("inventory",type=Path)
    p.add_argument("--receipt",type=Path)
    args=p.parse_args()
    assemble(args.directory,args.inventory,args.receipt)
