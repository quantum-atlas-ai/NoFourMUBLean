"""Build exactly the published center boxes, gauge, and frozen normal Gram for seed 1."""
from fractions import Fraction
import gzip
import json
from pathlib import Path
from shutil import copy2
import sys

from mpmath import mp

from continue_proofs_dec03 import build,t
repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
sys.path.insert(0,str(t/"physical-gram-repro"))
from check_atlas_tangent_norms import read_atlas
from export_atlas_center_trig import pair
from export_atlas_frozen_basis import vector
from export_wholeball_stored_jacobian import data

mp.dps=90
p=t/"group00-geometry-qa"
backup=t/"seed1-center-boxes"
backup.mkdir(exist_ok=True)
templates=t/"four-center-rectangles"
oq=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
root=t/"oq-mub6-70cd56c9"
side=oq/"CenterAtlasBatch/Record0001.lean"
center=oq/"SeedAtlasSeedOnePhysicalCenter.lean"

def retain(path, contents):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==contents,path
    else:
        path.write_bytes(contents)

def install(folder,name,body):
    packed=body.encode()
    retain(backup/(name+".lean"),packed)
    retain(p/"MUB6Joint"/folder/(name+".lean"),packed)

def dyadic(x):
    return mp.mpf(x[0])*mp.mpf(2)**x[1]

def cis(seq):
    return [mp.exp(1j*dyadic(x)) for x in seq]

def square(xs):
    return mp.matrix([xs[i:i+3] for i in range(0,9,3)])

def rational(q):
    return f"({q.numerator}/{q.denominator})"

def table(name,typ,rows,private=True):
    attr="private " if private else ""
    return f"{attr}def {name} : {typ} := Matrix.of ![\n  " + ",\n  ".join(map(vector,rows)) + "]\n"

record=json.loads(gzip.decompress((t/"seed1-original-center-line.json.gz").read_bytes()))["record"]
seed=read_atlas()[1]
assert record["source_theta0_hex"]==seed["theta0"] and record["source_orientation"]==seed["o"]==1
h,v=record["sides"]
assert h["side"]=="horizontal" and v["side"]=="vertical"
angles=cis(h["theta"])
E=square([1,1,1,1,*angles[:2],1,*angles[2:]])
B=square([1,1,1,*cis(h["p"])])
C=square([1,1,1,*cis(v["p"])]).T
Y=B.H**-1
H=mp.matrix(6)
H[:3,:3]=E
H[:3,3:]=B
H[3:,:3]=C
H[3:,3:]=-C*E.H*Y
original,ranges,angles,unique,traces,bare,left=data(seed,jacobian_scale=16,left_denominator=16384)

def array(z,im):
    coord=lambda e: e.imag if im else e.real
    rows=[[int(mp.nint(2**44*coord(z[i,j]))) for j in range(z.cols)] for i in range(z.rows)]
    return "Matrix.of ![\n    " + ",\n    ".join(map(vector,rows)) + "]"

for file in (side,center):
    retain(p/file,(root/file).read_bytes())

rect=(templates/"Seed2346.lean").read_text().replace("2346","0001")
a=rect.index("  re :=")
b=rect.index("private theorem checks",a)
r=table("stored","Matrix (Fin 6) (Fin 6) ℚ",[[rational(x) for x in original[i:i+6]] for i in range(0,36,6)],False)
rect=rect[:a]+f"  re := {array(H,False)}\n  im := {array(H,True)}\n  yr := {array(Y,False)}\n  yi := {array(Y,True)}\n\n" + r + "\n"+rect[b:]
install("PilotBox","Seed0001",rect)
names={angle:f"t{i}" for i,angle in enumerate(unique)}
def short(z):
    return f"private def {names[z]} : Short := ⟨{rational(z)}, "+", ".join(map(pair,traces[z]))+"⟩"
gauge=(templates/"Gauge2346.lean").read_text().replace("2346","0001")
gauge=gauge.replace("import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00\n","")
gauge=gauge.replace("open QatlibOpenQuestions.MUB6.FourierSeedReuse\n","")
gauge=gauge.replace("Group00.seed0001.phases","stored")
a=gauge.index("private def t")
b=gauge.index("private theorem gauges",a)
grid=[[names[x] for x in row] for row in angles[:5]]
gauge_data="\n".join(short(z) for z in sorted(set(x for row in angles[:5] for x in row)))
gauge=gauge[:a]+gauge_data+"\n\n"+table("data","Gauge.Values",[grid[0],*grid])+"\n"+gauge[b:]
install("PilotBox","Gauge0001",gauge)
gram=(t/"physical-gram-repro/four-pilots/Stored2346.lean").read_text().replace("2346","0001")
gram=gram.replace("import MUB6Joint.PilotGram.Physical\n","import MUB6Joint.PilotGram.Physical\nimport MUB6Joint.PilotBox.Seed0001\n")
gram=gram.replace(" QatlibOpenQuestions.MUB6.FourierSeedReuse","").replace("open NormalGram StoredJacobian","open NormalGram StoredJacobian MUB6Joint.PilotBox.Seed0001")
gram=gram.replace("Group00.seed0001.phases","stored")
a=gram.index("private def t")
b=gram.index("private def reference",a)
grids="\n".join(short(z) for z in unique)+"\n\n"
grids+=table("data","Matrix P (Fin 6) Short",[[names[z] for z in row] for row in angles])
grids+=table("raw","Matrix K N ℤ",bare)+table("inverseInt","Matrix N K ℤ",left)
gram=gram[:a]+grids+"\n"+gram[b:]
install("PilotGram","Stored0001",gram)

actual="""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOnePhysicalCenter
import MUB6Joint.PilotBox.EntryError
import MUB6Joint.PilotBox.Gauge0001
import MUB6Joint.PilotGram.Stored0001
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.ActualCenter0001
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record0001
open MUB6Joint.PilotBox.Seed0001

/-- The exact seed 1 center is a physical Hadamard with a matching stored phase lift
and positive definite Gram of the frozen normal Jacobian. -/
theorem center : ∃ (h v : Space) (q : Matrix S S ℝ),
    h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
    v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
    FourierPilot.Physical (whole (rationalPoint horizontalTheta) h v) ∧
    whole (rationalPoint horizontalTheta) h v = GramContinuation.phaseMatrix6 q ∧
    Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18 ∧
    let A := StoredJacobian.frozenJac (NormalBasis.horizontal q)
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  obtain ⟨h,v,hb,vb,_,_,_,_,phys⟩ := SeedOnePhysicalCenter.physical
  obtain ⟨q,phase,gap⟩ := center_gauge _ _ hb vb
  have equality : whole (rationalPoint horizontalTheta) h v = GramContinuation.phaseMatrix6 q := by
    ext i j
    have entry := phase i j
    rw [phys.1 i j,Complex.ofReal_one,one_mul] at entry
    exact entry.symm
  exact ⟨h,v,q,hb,vb,phys,equality,gap,MUB6Joint.PilotGram.Stored0001.physical_gram _ (entry_error gap)⟩

#print axioms center
run_cmd do
  for ax in ← Lean.collectAxioms ``center do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.ActualCenter0001
"""
install("PilotBox","ActualCenter0001",actual)
print("Prepared two released center boxes, gauge, stored Jacobian, and the physical center consumer.",flush=True)
if "--build" in sys.argv:
    for key,root in (("seed1-original-rectangle-enclosures","MUB6Joint.PilotBox.Seed0001"),
                     ("seed1-physical-stored-horizontal-gauge","MUB6Joint.PilotBox.Gauge0001"),
                     ("seed1-physical-frozen-normal-gram","MUB6Joint.PilotGram.Stored0001"),
                     ("seed1-actual-center-and-frozen-normal-gram","MUB6Joint.PilotBox.ActualCenter0001")):
        build(key,p,[root],4)
