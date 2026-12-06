"""Emit the exact source-bound integer Jacobian error mass and rational transport.

The Lean data checks recompute every entry using the original frozen xnum and
the captured completion boxes. The independent Python checks reject a change
to any of the three pinned packet identities or to the released basis/atlas.
"""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

from preflight_seed_c1_direct import source_frames, weight_tables, ROW_PAIRS, exact_int
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
QROOT="QatlibOpenQuestions.MUB6.SeedAtlas."


def load(p):
    x=p.read_bytes()
    return hashlib.sha256(x).hexdigest(),json.loads(gzip.decompress(x))


def matrix(a):
    return "Matrix.of ![\n  "+",\n  ".join("!["+", ".join(map(str,r))+"]" for r in a)+"\n]"


def rat(x):
    return f"({x.numerator}/{x.denominator})"


def generate(base,bundle,projected,basis,out):
    bs,b=load(base);us,u=load(bundle);ps,p=load(projected)
    sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    assert p["source"]=={"base_sha256":bs,"bundle_sha256":us}
    assert b["source"]=={"atlas_sha256":EXPECTED_SHA256,"basis_sha256":SOURCE_SHA,"bundle_sha256":us}
    assert sha(ATLAS)==EXPECTED_SHA256 and sha(basis)==SOURCE_SHA
    seed=b["seed"];assert seed==u["seed"]==p["seed"]
    a=json.loads(gzip.decompress(ATLAS.read_bytes()))["seeds"][seed]
    bas=json.loads(basis.read_bytes());X,*_=source_frames(a,bas,u["tangent"])
    weight,_,radius=weight_tables(u["completion"])
    assert weight==b["data"]["weight_num"] and radius==b["data"]["radius_num"]
    den=36*max(F.from_float(float.fromhex(v)).denominator for r in bas["T_hex"] for v in r)
    Xnum=[[exact_int(x,den) for x in r] for r in X]
    R=u["gram"]["reference_scaled_4096"];scale=2**62*den;d=4096*scale
    mass=[]
    for i in range(30):
        a0,a1=ROW_PAIRS[i%15]
        row=[]
        for j in range(21):
            delta=[Xnum[a0*6+k][j]-Xnum[a1*6+k][j] for k in range(6)]
            mid=sum(weight[i][k]*delta[k] for k in range(6))
            rad=2**13*sum(radius[i][k]*abs(delta[k]) for k in range(6))
            row.append(abs(4096*mid-R[i][j]*scale)+4096*rad)
        mass.append(row)
    assert F(sum(z*z for r in mass for z in r),d*d)==F(b["residuals"]["jacobian_frob_square"])
    assert F(max(z for r in mass for z in r),d)==F(b["residuals"]["jacobian_entry_upper"])
    bound=F(p["left"]["A_error"])
    assert sum(z*z for r in mass for z in r)*bound.denominator**2<=bound.numerator**2*d*d
    out.mkdir(parents=True,exist_ok=True)
    stem=f"SeedAtlasSeed{seed:04}";ns=f"{QROOT}ExactCenterGram.Seed{seed}.JacobianMass"
    g=f"{QROOT}NormalGram.Seed{seed}"
    fc=f"{QROOT}ForcedCompletion.Seed{seed}"
    data=f"""module
public import {PREFIX}{stem}NumericGram
public import {PREFIX}{stem}NumericCompletion
public import {PREFIX}SeedAtlasGenericJacobianBox
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
namespace {ns}
open NormalBasis (xnum xscale)
open NormalGram (K N)
open StoredJacobian (rows rowIndex isImag)
open ExactCenterGram (coBox)
open Orientation (RBall)

def refNum : Matrix K N ℤ := {g}.referenceInt
def weightNum : Matrix K (Fin 6) ℤ := {matrix(weight)}
def radiusNum : Matrix K (Fin 6) ℤ := {matrix(radius)}
def errorNum : Matrix K N ℤ := {matrix(mass)}
def diffNum (i : K) (k : Fin 6) (j : N) : ℤ :=
  xnum ((rows (rowIndex i)).1,k) j-xnum ((rows (rowIndex i)).2,k) j
def scale : ℤ := 2^62*xscale
def midNum (i : K) (j : N) : ℤ := ∑ k, weightNum i k*diffNum i k j
def radNum (i : K) (j : N) : ℤ := 2^13*∑ k,radiusNum i k*|diffNum i k j|
def rawBox (i : K) (k : Fin 6) : RBall :=
  coBox (isImag i) ({fc}.centerBox (1/2^18) (rows (rowIndex i)).1 k *
    ({fc}.centerBox (1/2^18) (rows (rowIndex i)).2 k).conj)

theorem source_raw_binding : ∀ i k, (rawBox i k).m=(weightNum i k:ℚ)/2^62 ∧
    (rawBox i k).r=(radiusNum i k:ℚ)/2^49 := by
  intro i; fin_cases i <;> decide +kernel

theorem ref_binding (i : K) (j : N) : {g}.reference i j=(refNum i j:ℚ)/4096 := rfl

theorem error_checked : ∀ i j, errorNum i j=|4096*midNum i j-refNum i j*scale|+4096*radNum i j := by
  intro i; fin_cases i <;> decide +kernel

theorem max_checked : ∀ i j, errorNum i j ≤ scale := by
  intro i; fin_cases i <;> decide +kernel

theorem mass_checked : (∑ i, ∑ j, errorNum i j^2)*({bound.denominator}:ℤ)^2 ≤
    {bound.numerator}^2*(4096*scale)^2 := by decide +kernel

#print axioms source_raw_binding
#print axioms error_checked
#print axioms mass_checked
run_cmd do
  for decl in [``source_raw_binding,``ref_binding,``error_checked,``max_checked,``mass_checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    rational=f"""module
public import {PREFIX}{stem}JacobianMassData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace {ns}
open NormalBasis (xscale denominator)
open NormalGram (K N)

def midpoint (i : K) (k : Fin 6) : ℚ := (weightNum i k:ℚ)/2^62
def radius (i : K) (k : Fin 6) : ℚ := (radiusNum i k:ℚ)/2^49
def difference (i : K) (k : Fin 6) (j : N) : ℚ := (diffNum i k j:ℚ)/(xscale:ℚ)
def delta (i : K) (j : N) : ℚ := (errorNum i j:ℚ)/(4096*(scale:ℚ))

private theorem mid_eq (i : K) (j : N) :
    (∑ k, midpoint i k*difference i k j)=(midNum i j:ℚ)/(scale:ℚ) := by
  rw [midNum,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [midpoint,difference,Int.cast_mul,scale,Int.cast_pow,Int.cast_ofNat,div_mul_div_comm]

private theorem rad_eq (i : K) (j : N) :
    (∑ k, radius i k*|difference i k j|)=(radNum i j:ℚ)/(scale:ℚ) := by
  rw [radNum,Int.cast_mul,Int.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [radius,difference,abs_div,abs_of_pos (show (0:ℚ)< xscale by norm_num [xscale,denominator])]
  simp only [Int.cast_mul,Int.cast_abs,scale,Int.cast_pow,Int.cast_ofNat]
  field_simp

theorem rational_entry (i : K) (j : N) :
    |{g}.reference i j-(∑ k,midpoint i k*GenericJacobianBox.d i k j)|+
      (∑ k,radius i k*|GenericJacobianBox.d i k j|) ≤ delta i j := by
  change |{g}.reference i j-(∑ k,midpoint i k*difference i k j)|+
      (∑ k,radius i k*|difference i k j|) ≤ delta i j
  have s : (0:ℚ)< scale := by norm_num [scale,xscale,denominator]
  have e : (refNum i j:ℚ)/4096-(midNum i j:ℚ)/(scale:ℚ) =
      ((refNum i j:ℚ)*(scale:ℚ)-4096*(midNum i j:ℚ))/(4096*(scale:ℚ)) := by field_simp
  have r : (radNum i j:ℚ)/(scale:ℚ)=4096*(radNum i j:ℚ)/(4096*(scale:ℚ)) := by field_simp
  rw [ref_binding,mid_eq,rad_eq,e,r,abs_div,abs_of_pos (mul_pos (by norm_num) s),←add_div,delta,error_checked]
  push_cast
  rw [abs_sub_comm]

theorem delta_le (i : K) (j : N) : delta i j ≤ (1/4096:ℚ) := by
  have hpos : (0:ℚ)<4096*(scale:ℚ) := by norm_num [scale,xscale,denominator]
  apply (div_le_iff₀ hpos).mpr
  have h : (errorNum i j:ℚ) ≤ (scale:ℚ) := by exact_mod_cast max_checked i j
  linarith only [h]

theorem rational_mass : (∑ i, ∑ j, delta i j^2) ≤ ({rat(bound)}:ℚ)^2 := by
  have h : ((∑ i, ∑ j, errorNum i j^2 : ℤ):ℚ)*({bound.denominator}:ℚ)^2 ≤
      ({bound.numerator}:ℚ)^2*(4096*(scale:ℚ))^2 := by exact_mod_cast mass_checked
  have hpos : (0:ℚ)<4096*(scale:ℚ) := by norm_num [scale,xscale,denominator]
  simp only [delta,div_pow,←Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  push_cast at h
  have h' : (∑ i, ∑ j, (errorNum i j:ℚ)^2) ≤ ({rat(bound)}:ℚ)^2*(4096*(scale:ℚ))^2 := by
    linarith only [h]
  simpa only [div_pow] using h'

#print axioms rational_entry
#print axioms rational_mass
run_cmd do
  for decl in [``rational_entry,``delta_le,``rational_mass] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    jobs=[]
    for name,src in [("JacobianMassData",data),("JacobianMassRational",rational)]:
        f=out/(stem+name+".lean");f.write_text(src);jobs.append(dict(module=PREFIX+f.stem,source_sha256=sha(f)))
    result=dict(seed=seed,base_sha256=bs,bundle_sha256=us,projected_sha256=ps,atlas_sha256=EXPECTED_SHA256,basis_sha256=SOURCE_SHA,
        bound=str(bound),scale=scale,modules=jobs)
    (out/"jacobian-mass-manifest.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","bundle","projected","basis","out"):p.add_argument(x,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.base,a.bundle,a.projected,a.basis,a.out),indent=2))
