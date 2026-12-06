"""Bind the exact source rounded left proposal and its reference defect.

Input packet digests are checked against the independently generated projected
packet. The output still requires Lean verification; physical Jacobian box and
actual inverse assumptions remain explicit in its final perturbation theorem.
"""
import argparse, gzip, hashlib, json
from fractions import Fraction as F
from pathlib import Path
from export_seed_c1_list_gram import rows
from export_seed_c1_rounded_gram import PREFIX,rat


def load(p):
    x=p.read_bytes()
    return hashlib.sha256(x).hexdigest(),json.loads(gzip.decompress(x))


def generate(bp,bundle_path,pp,out):
    base_sha,base=load(bp);bundle_sha,bundle=load(bundle_path);packet_sha,p=load(pp)
    assert p["source"]=={"base_sha256":base_sha,"bundle_sha256":bundle_sha}
    assert p["seed"]==base["seed"]==bundle["seed"]
    seed=p["seed"];l=p["left"];R=bundle["gram"]["reference_scaled_4096"]
    W=l["W0_num"];L=l["L"]["numerator"];Wr=l["W0_round"]["numerator"]
    assert l["W0_scale"]==2**32 and l["L"]["scale"]==l["W0_round"]["scale"]==2**20
    assert len(R)==30 and all(len(r)==21 for r in R)
    assert len(W)==21 and all(len(r)==30 for r in W)
    assert len(L)==21 and all(len(r)==21 for r in L)
    for i in range(21):
        for j in range(30):
            assert sum(a*b for a,b in zip(L[i],R[j]))==W[i][j]
    cols=[list(a) for a in zip(*R)]
    rounding=F(l["W0_round_error"]);defect=F(l["left_defect"])
    assert sum((2**20*W[i][j]-2**32*Wr[i][j])**2 for i in range(21) for j in range(30))<=(rounding*2**32*2**20)**2
    assert sum((sum(W[i][k]*R[k][j] for k in range(30))-2**32*4096*(i==j))**2 for i in range(21) for j in range(21))<=(defect*2**32*4096)**2
    head=f"SeedAtlasSeed{seed:04}"
    ns=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed{seed:04}.LeftBinding"
    gram=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed{seed:04}"
    left=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed{seed:04}.LeftExact"
    out.mkdir(parents=True,exist_ok=True)
    LBound=F(l["L"]["bound"]);WRBound=F(l["W0_round"]["bound"]);WBound=F(l["W0_bound"])
    AError=F(l["A_error"]);WError=F(l["W_error"]);actualW=F(base["lower"]["W"])
    assert WRBound+rounding==WBound
    assert (defect+WBound*AError)*actualW+LBound*AError==WError
    # A numerical data leaf and a separate analytic transport leaf.
    data=f"""module
public import {PREFIX}.SeedAtlasRoundedDifference
public import {PREFIX}.{head}ProjectedLeftExact
public import {PREFIX}.{head}ListGramLeftFactor
public import {PREFIX}.{head}ListGramLeftRounded
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix
namespace {ns}
open RoundedCrossProduct
def refRows : Fin 30 → List ℤ := {rows(R)}
def refCols : Fin 21 → List ℤ := {rows(cols)}
def WNum : Matrix (Fin 21) (Fin 30) ℤ := fun i j => ({left}.rows i).getD j.val 0
def identityNum : Matrix (Fin 21) (Fin 21) ℤ := 4096 • 1
theorem ref_lengths : ∀ i, (refRows i).length=21 := by decide +kernel
theorem cols_lengths : ∀ j, (refCols j).length=30 := by decide +kernel
theorem cols_binding (j : Fin 21) : refCols j = List.ofFn (fun i : Fin 30 => (refRows i).getD j.val 0) := by
  fin_cases j <;> decide +kernel
theorem left_values (i : Fin 21) :
    ∀ j : Fin 30, RoundedGramCertificate.listDot ({gram}.ListLeftFactor.numeratorRows i) (refRows j)=WNum i j := by
  fin_cases i <;> decide +kernel

theorem rounding_mass : ((∑ i, ∑ j, ((1048576:ℤ)*WNum i j-4294967296*{gram}.ListLeftRounded.cert.toCert.numerator i j)^2 : ℤ):ℚ)
    ≤ ({rat(rounding)}*(4294967296:ℚ)*1048576)^2 := by decide +kernel

theorem defect_mass : ((∑ i, ∑ j, (errorEntry {left}.rows refCols identityNum {left}.scale i j)^2 : ℤ):ℚ)
    ≤ ({rat(defect)}*(4294967296:ℚ)*4096)^2 := by decide +kernel
#print axioms rounding_mass
#print axioms defect_mass
run_cmd do
  for decl in [``left_values,``cols_binding,``rounding_mass,``defect_mass] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    dm=head+"LeftReferenceData";f=out/(dm+".lean");f.write_text(data)
    jobs=[dict(module=PREFIX+"."+dm,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest())]
    mod=head+"LeftReferenceBinding"
    proof=f"""module
public import {PREFIX}.{dm}
public import {PREFIX}.SeedAtlasGenericProjectedInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace {ns}
open RoundedCrossProduct
open RoundedDifference
open NormalGram (K N)
open NormalGram.Seed0 (Op canonicalLeft length length_add length_nonneg)
noncomputable def reference : Matrix K N ℝ := realMatrix refRows 4096
noncomputable def factor : Matrix N N ℝ :=
  RoundedGramCertificate.realMatrix {gram}.ListLeftFactor.cert.toCert.numerator {gram}.ListLeftFactor.cert.toCert.denominator
noncomputable def roundedLeft : Matrix N K ℝ :=
  RoundedGramCertificate.realMatrix {gram}.ListLeftRounded.cert.toCert.numerator {gram}.ListLeftRounded.cert.toCert.denominator

theorem reference_columns : (realMatrix (k:=30) refCols 4096)ᵀ=reference := by
  ext i j
  change ((refCols j).getD i.val 0:ℝ)/4096=((refRows i).getD j.val 0:ℝ)/4096
  rw [cols_binding,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

theorem left_identity : {left}.W0 = factor*referenceᵀ := by
  ext i j
  change (WNum i j:ℝ)/({left}.scale:ℝ)=
    (realMatrix (k:=21) {gram}.ListLeftFactor.numeratorRows {gram}.ListLeftFactor.cert.toCert.denominator *
      (realMatrix (k:=21) refRows 4096)ᵀ) i j
  have he := exact_product_entry {gram}.ListLeftFactor.cert.numeratorRows refRows
    {gram}.ListLeftFactor.lengths_checked.1 ref_lengths
    (d:={gram}.ListLeftFactor.cert.toCert.denominator) (e:=4096)
    (by decide +kernel) (by decide +kernel) i j
  have hv := left_values i j
  change RoundedGramCertificate.listDot ({gram}.ListLeftFactor.cert.numeratorRows i) (refRows j) = WNum i j at hv
  have hscale : ({gram}.ListLeftFactor.cert.toCert.denominator:ℝ)*((4096:ℤ):ℝ)=({left}.scale:ℝ) := by
    norm_num [{gram}.ListLeftFactor.cert,RoundedGramCertificate.ListCertificate.toCert,{left}.scale]
  have hq := congrArg (fun z : ℤ => (z:ℝ)/({left}.scale:ℝ)) hv
  have hh := he
  rw [hscale] at hh
  exact hq.symm.trans hh.symm

theorem rounding_bound (x : K → ℝ) : length (({left}.W0-roundedLeft)*ᵥx)≤(({rat(rounding)}:ℚ):ℝ)*length x := by
  have h := mixed_scale_difference_bound WNum {gram}.ListLeftRounded.cert.toCert.numerator
    (d:=4294967296) (e:=1048576) (by decide +kernel) (by decide +kernel) ({rat(rounding)}:ℚ) (by norm_num) x
    (by simpa only [←mul_assoc,Int.cast_ofNat] using rounding_mass)
  exact h

theorem rounded_op (x : K → ℝ) : length (roundedLeft*ᵥx)≤(({rat(WRBound)}:ℚ):ℝ)*length x := by
  simpa only [roundedLeft,{gram}.ListLeftRounded.bound_eq] using {gram}.ListLeftRounded.rounded_bound x

theorem left_op (x : K → ℝ) : length ({left}.W0*ᵥx)≤(({rat(WBound)}:ℚ):ℝ)*length x := by
  have split : {left}.W0*ᵥx=roundedLeft*ᵥx+({left}.W0-roundedLeft)*ᵥx := by rw [Matrix.sub_mulVec]; abel
  rw [split]
  refine (length_add _ _).trans ((add_le_add (rounded_op x) (rounding_bound x)).trans ?_)
  ring_nf
  exact le_rfl

theorem identity_binding : RoundedGramCertificate.realMatrix identityNum 4096=(1:Matrix N N ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [identityNum,RoundedGramCertificate.realMatrix,Matrix.one_apply,h]

theorem left_defect (x : N → ℝ) :
    length (({left}.W0*reference-1)*ᵥx)≤(({rat(defect)}:ℚ):ℝ)*length x := by
  rw [←reference_columns,←identity_binding]
  unfold {left}.W0
  apply rounded_product_bound_rat {left}.rows refCols identityNum {left}.lengths cols_lengths
    (d:={left}.scale) (e:=4096) (by decide +kernel) (by decide +kernel) ({rat(defect)}:ℚ) (by norm_num) x
  simpa only [←mul_assoc,Int.cast_ofNat,{left}.scale] using defect_mass

theorem physical_left_error (A : Matrix K N ℝ)
    (unit : IsUnit (Aᵀ*A).det) (realop : Op (canonicalLeft A) (({rat(actualW)}:ℚ):ℝ))
    (diff : Op (A-reference) (({rat(AError)}:ℚ):ℝ)) :
    Op ({left}.W0-canonicalLeft A) (({rat(WError)}:ℚ):ℝ) := by
  have lop : Op factor (({rat(LBound)}:ℚ):ℝ) := by
    intro x
    simpa only [factor,{gram}.ListLeftFactor.bound_eq] using {gram}.ListLeftFactor.rounded_bound x
  have refop : Op (factor*referenceᵀ) (({rat(WBound)}:ℚ):ℝ) := by rw [←left_identity]; exact left_op
  have defect : Op ((factor*referenceᵀ)*reference-1) (({rat(defect)}:ℚ):ℝ) := by rw [←left_identity]; exact left_defect
  have result := NormalGram.GenericProjectedInverse.rounded_left_error A reference factor unit
    (({rat(actualW)}:ℚ):ℝ) (({rat(WBound)}:ℚ):ℝ) (({rat(LBound)}:ℚ):ℝ)
    (({rat(AError)}:ℚ):ℝ) (({rat(defect)}:ℚ):ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    realop lop refop diff defect
  rw [←left_identity] at result
  convert result using 1; norm_num

#print axioms left_identity
#print axioms physical_left_error
run_cmd do
  for decl in [``left_identity,``rounding_bound,``left_op,``left_defect,``physical_left_error] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    f=out/(mod+".lean");f.write_text(proof);jobs.append(dict(module=PREFIX+"."+mod,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
    m=dict(seed=seed,base_sha256=base_sha,bundle_sha256=bundle_sha,packet_sha256=packet_sha,modules=jobs)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","bundle","packet","out"):p.add_argument(x,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.base,a.bundle,a.packet,a.out),indent=2))
