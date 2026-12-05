"""Factor the audited two-sided physical germ and instantiate it on the original Fourier inputs."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import build,t

project=t/"oq-mub6-70cd56c9"
branch=t.parent/"mub6-fourier-sc175-20261204"
base=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
lib=".".join(base.parts)
old=base/"SeedAtlasSeedOneGerm.lean"
original=(project/old).read_text()
assert (branch/old).read_text()==original
ns="QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms"
cur=project/base
sub=cur/"PublishedGerms"
sub.mkdir(exist_ok=True)

def put(path,contents):
    data=contents.encode()
    if path.exists():
        assert path.read_bytes()==data,path
    else:
        path.write_bytes(data)

first=original[:original.index("\nsection\nopen Record0001")]
second=original[original.index("\nnamespace ",original.index("\nend QatlibOpenQuestions.MUB6.SeedAtlas.SeedOneGerm")):
                original.index("\nsection\nopen Trig.Record0001")]
first=first.replace("CenterAtlasBatch.Record0001","SeedAtlasOrientedRootFromChecks")
first=first.replace("import Mathlib.Tactic.FunProp", "import Mathlib.Tactic.FunProp\nimport Mathlib.Tactic.FinCases")
first=first.replace("# The physical Hadamard germ at the second published seed",
                    "# Common analytic Hadamard completion of published side roots")
first=first.replace("private theorem checked_germ","/-- The released side checks imply a signed analytic solution near its exact center. -/\ntheorem checked_germ")
second=second.replace("private theorem join_germs","/-- The oriented analytic sides complete a physical germ in every original parameter frame. -/\ntheorem join_germs")
body=(first+f"\nend {ns}\n"+second).replace("QatlibOpenQuestions.MUB6.SeedAtlas.SeedOneGerm",ns)
tight_margin = """/-- The stronger radius comparison reuses the original interval estimates. -/
theorem tight_of_margin (c : Side) (ok : c.check = true)
    (strict : c.bNum*c.qDen*(c.epsDen*2)+c.qNum*c.bDen < c.bDen*c.qDen) :
    (SideGerm.tight c).check = true := by
  simp only [Side.check, decide_eq_true_eq] at ok ⊢
  rcases ok with ⟨hdy, hdf, hdj, hbDen, hqDen, heps, hb, hq, hquot, _, hB, hE⟩
  exact ⟨hdy, hdf, hdj, hbDen, hqDen, mul_pos heps (by decide), hb, hq, hquot, strict, hB, hE⟩

"""
body+="\n"+tight_margin
body+=f"""
#print axioms checked_germ
#print axioms join_germs
run_cmd do
  for thm in #[``checked_germ, ``join_germs] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{thm}} uses {{ax}}"
end {ns}
"""
put(sub/"Core.lean",body)
source=json.loads((t/"all-97-original-fourier-center-inputs-dec05.json").read_bytes())
ids=list(map(int,source))
assert len(ids)==97 and ids[16:20]==[2681,2683,2685,2687]
for offset in range(0,len(ids),4):
    group=offset//4
    name=f"Group{group:02}"
    numbers=ids[offset:offset+4]
    mods=[f"{lib}.PublishedGerms.Core"]
    for i in numbers:
        rec=cur/"CenterAtlasBatch"/f"Record{i:04}.lean"
        assert sha256(rec.read_bytes()).hexdigest()==source[str(i)]["lean_sha256"]
        mods.append(f"{lib}.CenterAtlasBatch.Record{i:04}")
    header=["module","",*("public import " + mod for mod in mods),"import Mathlib.Tactic.FinCases",
            "import Lean.Util.CollectAxioms","","/-! Physical analytic completions of the original Fourier charts.",
            "oq_supports: mub6","-/","","@[expose] public section","","set_option autoImplicit false",
            "set_option warningAsError true","set_option maxRecDepth 22000","set_option maxHeartbeats 6000000","",
            f"namespace {ns}.{name}","open QatlibOpenQuestions.MUB6.SeedSide",
            "open Center Neighborhood",""]
    for i in numbers:
        header.extend(["section",f"open Trig.Record{i:04}","",
            f"/-- Physical analytic Hadamard completion near the original seed {i} in its exact parameter chart. -/",
            f"theorem germ{i} : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=",
            "  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)",
            "    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks",
            "      (tight_of_margin horizontal horizontal_checks (by decide +kernel))",
            "      (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            "      (by decide +kernel) (by decide +kernel) (by decide +kernel))",
            "    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks",
            "      (tight_of_margin vertical vertical_checks (by decide +kernel))",
            "      (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            "      (by decide +kernel) (by decide +kernel) (by decide +kernel))",
            "",f"#print axioms germ{i}","","end",""])
    names=", ".join(chr(96)*2+f"germ{i}" for i in numbers)
    header.extend(["run_cmd do",f"  for thm in #[{names}] do",
                   "    for ax in ← Lean.collectAxioms thm do",
                   "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
                   '        throwError "{thm} uses {ax}"',"",f"end {ns}.{name}",""])
    put(sub/(name+".lean"),"\n".join(header))
print("Prepared the common theorem and the signed 97 actual germ applications.",flush=True)
build("published-germ-common-oriented-roots-and-matrix-completion",project,[f"{lib}.PublishedGerms.Core"],4)
build("published-group04-actual-Hadamard-germs",project,[f"{lib}.PublishedGerms.Group04"],6)
