"""Generate small literal SC175 propositions that Lean checks against the actual fields with change."""
from pathlib import Path
from fractions import Fraction
import re

from continue_proofs_dec03 import t

tables = (t/"sc175-light-qa/KernelAtlas/SC175Replay/Data.lean").read_text()
edge = (t/"sc175-pure-edge-arithmetic/KernelAtlas/SC175Replay/EdgeTables.lean").read_text()
out = t/"sc175-literal-param-sources"
out.mkdir(exist_ok=True)
head="""import KernelAtlas.X.SC175.T2Data
{extra}
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

"""
end="\nend NoFourMUBs.KernelAtlas.X.SC175.CoverParams\n"
def parse(text, field):
    return re.findall(rf"^  {field} := ([^\n]+)",text,re.M)[-1]

par = {key: parse(edge,key) for key in (
    "pihi","s6hi","i6hi","x29hi","rbar","rFbar","Kbar","E","eps1","rHbar","nbar","tcol","DT")}
z=parse(tables,"Z")
assert z=="268435456"
ke,ez,g=(parse(tables,key) for key in ("ke","eZ","g"))
e=par["E"]
scalars=f"""/-- Scalar inequalities for the original SC175 tangent parameters. -/
theorem scalar_bounds :
    pq.E * (12 + pq.E) * cfg.Z ^ 2 ≤ (t2cfg.ke : ℚ) ∧
    pq.E * cfg.Z ≤ (t2cfg.eZ : ℚ) ∧ 0 < tq2.DT ∧ 0 ≤ tq2.rHbar ∧ 0 ≤ tq2.nbar := by
  change ({e} * (12+{e}) * ({z}:ℚ)^2 ≤ {ke}) ∧
    ({e} * {z} ≤ {ez}) ∧ (0 < ({par["DT"]}:ℚ)) ∧ (0 ≤ {par["rHbar"]}) ∧ (0 ≤ {par["nbar"]})
  decide +kernel

/-- The published norm parameter is nonnegative. -/
theorem nonnegative_bar : 0 ≤ pq.Kbar := by
  change 0 ≤ {par["Kbar"]}
  decide +kernel
"""
(out/"Scalars.lean").write_text(head.format(extra="")+scalars+end)
numeric=tables.split("noncomputable def t2cfg : T2Cfg where\n",1)[1].split("noncomputable def labs2",1)[0]
lin_txt, scal_txt = numeric.split("  sc := ",1)
def entries(src):
    return [list(map(int,line.split(", "))) for line in re.findall(r" => ⟨([0-9, ]+)⟩",src)]
linear=entries(lin_txt)
scalar=entries(scal_txt)
assert len(linear)==len(scalar)==4 and all(len(row)==12 for row in linear) and all(len(row)==7 for row in scalar)

for i in range(4):
    kV,kU,kN,kA,kB,kG,kP,kC1,kC2,kD1,kD2,k1=linear[i]
    sV,sR,sA1,sB1,sA2,sB2,s1=scalar[i]
    lstr=f"""/-- Literal rational upper bounds on the original records at depth {i}. -/
theorem level{i} : T2LevelOK cfg pq t2cfg tq2 {i} := by
  change
    let a := (2 : ℚ)^{i}/192
    let G := (2 : ℚ)^{g}
    let E := {e}
    let eW := (6+E)*{par["eps1"]}+E
    let Z := ({z}:ℚ)
    let piHi := {par["pihi"]}
    let Xb := {par["x29hi"]}*a
    let Kbar := {par["Kbar"]}
    let s6Hi := {par["s6hi"]}
    let i6Hi := {par["i6hi"]}
    let rH := {par["rHbar"]}
    let n := {par["nbar"]}
    let rF := {par["rFbar"]}
    let r := {par["rbar"]}
    let D := ({par["DT"]}:ℚ)
    let col := {par["tcol"]}
    4*piHi*a*G ≤ {kV} ∧ 4*piHi*rH*G/D ≤ {kU} ∧
    4*piHi*n*G ≤ {kN} ∧
    24*piHi^2*Z^2*(Kbar*Xb+rF)^2*G ≤ {kA} ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ {kB} ∧
    4*piHi^2*Xb^2*G ≤ {kG} ∧
    4*s6Hi*piHi^2*Z*Kbar*(3/2*a)*Xb*G ≤ {kP} ∧
    8*piHi^2*Z*Xb*rF*G ≤ {kC1} ∧ 8*piHi^2*Z*Xb*r*G ≤ {kC2} ∧
    4*piHi^2*Z*rF^2*G ≤ {kD1} ∧ 4*piHi^2*Z*r^2*G ≤ {kD2} ∧
    (20*piHi*a+8*piHi*rH*col+4*s6Hi*piHi*n+4*piHi^2*Xb^2)*eW*Z^2*G ≤ {k1} ∧
    4*piHi*a*G ≤ {sV} ∧ 4*piHi*r*G ≤ {sR} ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ {sA1} ∧
    4*s6Hi*piHi^2*Z*(Kbar*(3/2*a)*Xb+(2*Xb*r+r^2)*i6Hi)*G ≤ {sB1} ∧
    24*piHi^2*Z^2*(5*a*i6Hi+r)^2*G ≤ {sA2} ∧
    4*s6Hi*piHi^2*Z*((Xb+r)^2*i6Hi)*G ≤ {sB2} ∧
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ {s1}
  decide +kernel
"""
    (out/f"Level{i}.lean").write_text(head.format(extra="import KernelAtlas.Tangent2S\n")+lstr+end)

cfg=tables.split("noncomputable def tcfg2 : TCfg where\n",1)[1].split("noncomputable def t2cfg",1)[0]
offset=int(parse(cfg,"OT"))
data=list(map(int,parse(cfg,"TpL")[1:-1].split(", ")))
assert len(data)==144
col="""
private def column (k : ℕ) : Bool :=
  allI6 fun i => decide (sum6Q (fun j => |(t2cfg.tc.Tp k j i : ℚ) - t2cfg.tc.OT|) ≤ tq2.tcol * tq2.DT)

"""
def literal(k,i):
    terms=[data[36*k+6*j+i] for j in range(6)]
    assert sum(abs(v-offset) for v in terms)<=12
    return "decide ("+" + ".join(f"|({v}:ℚ)-{offset}|" for v in terms)+f" ≤ {par['tcol']}*({par['DT']}:ℚ))"
for k in range(4):
    col+=f"""private theorem col{k} : column {k} = true := by
  change ({" && ".join(literal(k,i) for i in range(6))}) = true
  decide +kernel

"""
col+="""
/-- The four published tangent columns satisfy the original row budgets. -/
theorem columns :
    (allNat 4 fun k => allI6 fun i =>
      decide (sum6Q (fun j => |(t2cfg.tc.Tp k j i : ℚ) - t2cfg.tc.OT|) ≤ tq2.tcol * tq2.DT)) = true := by
  change (column 3 && (column 2 && (column 1 && (column 0 && true)))) = true
  rw [col3, col2, col1, col0]
"""
(out/"Columns.lean").write_text(head.format(extra="")+col+end)
print("Prepared six literal modules from the pinned tables")
