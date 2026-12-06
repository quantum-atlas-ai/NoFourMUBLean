"""Generate the physical interval and projected operator transport for a raw jet."""
import argparse,gzip,json
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_raw_jets import PREFIX,ROOT
from export_seed_c1_tangent import rational,sha

def generate(base,packet,template,out,kind):
    b=json.loads(gzip.decompress(base.read_bytes()));p=json.loads(gzip.decompress(packet.read_bytes()))
    assert p["source"]["base_sha256"]==sha(base) and b["seed"]==p["seed"]
    seed=b["seed"];kindname="Third" if kind==3 else "Fourth";row=p[kindname.lower()];dim=4**kind
    q=F(row["raw_error"]);w=F(b["lower"]["W"]);e=F(p["left"]["W_error"]);t=F(row["raw_bound"]);c=F(row["projected"]["bound"]);rho=F(row["round_error"]);total=c+rho+w*q+e*t
    gram=f"{ROOT}RoundedGramCertificate.Seed{seed:04}";cross=f"{ROOT}RoundedCrossProduct.Seed{seed:04}"
    stem=f"SeedAtlasSeed{seed:04}Raw{kindname}";ns=f"{ROOT}FirstHessian.Seed{seed}.Raw{kindname}"
    s=template.read_text();a=s.index("noncomputable def scaledCoeff");z=s.index("theorem entry_bound",a)
    physical=s[a:z].replace("Fin 64",f"Fin {dim}").replace("cubicScale","coefficientScale")
    # The same scaled error proof is valid for both coefficient polynomials.
    def r(x):return f"(({rational(x)}:ℚ):ℝ)"
    text=f"""module
public import {PREFIX}{stem}Checks
public import {PREFIX}SeedAtlasSeed{seed:04}QuadraticResidual
public import {PREFIX}SeedAtlasSeed{seed:04}PhysicalJacobian
public import {PREFIX}SeedAtlasSeed{seed:04}ProjectedProduct{kindname}
public import {PREFIX}SeedAtlasGenericRawJetMass
public import {PREFIX}SeedAtlasGenericProjectedInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
open Matrix
namespace {ns}
open NormalGram (K N)
open NormalGram.Seed0 (Op length canonicalLeft)
open ExactCenterGram (H6 weighted normalJac)
open QuadraticProposal (secondWeight)
open ForcedCompletion.Seed{seed} (centerBox)
open FirstHessian.Seed{seed}
open ExactCenterGram.Seed{seed}.JacobianMass (true_inverse_norm true_left_error)

noncomputable def roundedReal : Matrix K (Fin {dim}) ℝ :=
  RoundedGramCertificate.realMatrix rounded roundingScale

noncomputable def projectedReal : Matrix N (Fin {dim}) ℝ :=
  RoundedGramCertificate.realMatrix {gram}.ListProjected{kindname}.cert.toCert.numerator roundingScale

{physical}
theorem raw_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (rawCoeff m-roundedReal) {r(q)} := by
  have hs : 0 < coefficientScale := by norm_num [coefficientScale,uDen]
  have hq : 0 < roundingScale := by norm_num [roundingScale]
  have entry (i : K) (j : Fin {dim}) :
      |(coefficientScale:ℝ)*rawCoeff m i j-(midNum i j:ℝ)| ≤ (radNum i j:ℝ) := by
    have sc : (coefficientScale:ℝ)≠0 := by exact_mod_cast hs.ne'
    change |(coefficientScale:ℝ)*(scaledCoeff m i j/(coefficientScale:ℝ))-(midNum i j:ℝ)|≤_
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ sc]
    exact scaled_error m box i j
  have mass : ((∑ i, ∑ j,errorNum i j^2 : ℤ):ℚ) ≤
      (({rational(q)}:ℚ)*((roundingScale:ℚ)*(coefficientScale:ℚ)))^2 := by
    have h : ((∑ i,∑ j,errorNum i j^2 : ℤ):ℚ)*({q.denominator}:ℚ)^2 ≤
        ({q.numerator}:ℚ)^2*((roundingScale:ℚ)*(coefficientScale:ℚ))^2 := by exact_mod_cast mass_checked
    have hh : ((∑ i,∑ j,errorNum i j^2 : ℤ):ℚ) ≤
        ({rational(q)}:ℚ)^2*((roundingScale:ℚ)*(coefficientScale:ℚ))^2 := by
      linarith only [h]
    simpa only [mul_pow] using hh
  exact GenericRawJetMass.rounded_mass (rawCoeff m) midNum radNum rounded errorNum
    hs hq {rational(q)} (by norm_num) entry error_binding mass

theorem rounded_bound (x : Fin {dim} → ℝ) :
    length (roundedReal*ᵥx) ≤ {r(t)}*length x := by
  have hd : {gram}.ListRaw{kindname}.cert.toCert.denominator = roundingScale := rfl
  simpa only [roundedReal,rounded,hd,{gram}.ListRaw{kindname}.bound_eq] using
    {gram}.ListRaw{kindname}.rounded_bound x

theorem projected_bound (x : Fin {dim} → ℝ) :
    length (projectedReal*ᵥx) ≤ {r(c)}*length x := by
  have hd : {gram}.ListProjected{kindname}.cert.toCert.denominator = roundingScale := rfl
  simpa only [projectedReal,hd,{gram}.ListProjected{kindname}.bound_eq] using
    {gram}.ListProjected{kindname}.rounded_bound x

theorem physical_projected_operator (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (canonicalLeft (normalJac m)*rawCoeff m) {r(total)} := by
  let W := canonicalLeft (normalJac m)
  let W0 := {cross}.LeftExact.W0
  have we : Op (W-W0) {r(e)} := by
    intro x
    have he := true_left_error m box x
    have eq : W-W0=-(W0-W) := by abel
    rw [eq,Matrix.neg_mulVec]
    simpa only [length,NormalGram.Seed0.energy,Pi.neg_apply,neg_sq,W,W0] using he
  have result := NormalGram.GenericProjectedInverse.projected_operator W W0 (rawCoeff m) roundedReal projectedReal
    {r(w)} {r(e)} {r(t)} {r(q)} {r(c)} {r(rho)} (by norm_num) (by norm_num)
    (true_inverse_norm m box) we rounded_bound (raw_error m box) projected_bound
    ({cross}.{kindname}.product_bound)
  have eq : {r(c)}+{r(rho)}+{r(w)}*{r(q)}+{r(e)}*{r(t)} = {r(total)} := by norm_num
  rw [eq] at result
  exact result

#print axioms raw_error
#print axioms physical_projected_operator
run_cmd do
  for decl in [``raw_error,``physical_projected_operator] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    # The first/rad functions are curried but Matrix's expected type also is.
    # Use explicit Matrix.of if elaboration requests constructor transparency.
    out.mkdir(parents=True,exist_ok=True)
    f=out/(stem+"Bound.lean");f.write_text(text)
    return dict(module=PREFIX+f.stem,source_sha256=sha(f),bound=str(total),template_sha256=sha(template))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","packet","template","out"):p.add_argument(x,type=Path)
    p.add_argument("--kind",type=int,choices=[3,4],required=True)
    a=p.parse_args();print(json.dumps(generate(a.base,a.packet,a.template,a.out,a.kind),indent=2))
