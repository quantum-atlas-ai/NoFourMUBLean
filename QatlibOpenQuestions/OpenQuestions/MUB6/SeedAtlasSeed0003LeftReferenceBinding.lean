module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003LeftReferenceData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectedInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding
open RoundedCrossProduct
open RoundedDifference
open NormalGram (K N)
open NormalGram.Seed0 (Op canonicalLeft length length_add length_nonneg)
noncomputable def reference : Matrix K N ℝ := realMatrix refRows 4096
noncomputable def factor : Matrix N N ℝ :=
  RoundedGramCertificate.realMatrix QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.toCert.numerator QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.toCert.denominator
noncomputable def roundedLeft : Matrix N K ℝ :=
  RoundedGramCertificate.realMatrix QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftRounded.cert.toCert.numerator QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftRounded.cert.toCert.denominator

theorem reference_columns : (realMatrix (k:=30) refCols 4096)ᵀ=reference := by
  ext i j
  change ((refCols j).getD i.val 0:ℝ)/4096=((refRows i).getD j.val 0:ℝ)/4096
  rw [cols_binding,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

theorem left_identity : QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0 = factor*referenceᵀ := by
  ext i j
  change (WNum i j:ℝ)/(QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale:ℝ)=
    (realMatrix (k:=21) QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.numeratorRows QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.toCert.denominator *
      (realMatrix (k:=21) refRows 4096)ᵀ) i j
  have he := exact_product_entry QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.numeratorRows refRows
    QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.lengths_checked.1 ref_lengths
    (d:=QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.toCert.denominator) (e:=4096)
    (by decide +kernel) (by decide +kernel) i j
  have hv := left_values i j
  change RoundedGramCertificate.listDot (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.numeratorRows i) (refRows j) = WNum i j at hv
  have hscale : (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert.toCert.denominator:ℝ)*((4096:ℤ):ℝ)=(QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale:ℝ) := by
    norm_num [QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.cert,RoundedGramCertificate.ListCertificate.toCert,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale]
  have hq := congrArg (fun z : ℤ => (z:ℝ)/(QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale:ℝ)) hv
  have hh := he
  rw [hscale] at hh
  exact hq.symm.trans hh.symm

theorem rounding_bound (x : K → ℝ) : length ((QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0-roundedLeft)*ᵥx)≤(((1/125000):ℚ):ℝ)*length x := by
  have h := mixed_scale_difference_bound WNum QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftRounded.cert.toCert.numerator
    (d:=4294967296) (e:=1048576) (by decide +kernel) (by decide +kernel) ((1/125000):ℚ) (by norm_num) x
    (by simpa only [←mul_assoc,Int.cast_ofNat] using rounding_mass)
  exact h

theorem rounded_op (x : K → ℝ) : length (roundedLeft*ᵥx)≤(((1371/1000):ℚ):ℝ)*length x := by
  simpa only [roundedLeft,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftRounded.bound_eq] using QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftRounded.rounded_bound x

theorem left_op (x : K → ℝ) : length (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0*ᵥx)≤(((21422/15625):ℚ):ℝ)*length x := by
  have split : QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0*ᵥx=roundedLeft*ᵥx+(QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0-roundedLeft)*ᵥx := by rw [Matrix.sub_mulVec]; abel
  rw [split]
  refine (length_add _ _).trans ((add_le_add (rounded_op x) (rounding_bound x)).trans ?_)
  ring_nf
  exact le_rfl

theorem identity_binding : RoundedGramCertificate.realMatrix identityNum 4096=(1:Matrix N N ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [identityNum,RoundedGramCertificate.realMatrix,Matrix.one_apply,h]

theorem left_defect (x : N → ℝ) :
    length ((QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0*reference-1)*ᵥx)≤(((3/62500):ℚ):ℝ)*length x := by
  rw [←reference_columns,←identity_binding]
  unfold QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0
  apply rounded_product_bound_rat QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.rows refCols identityNum QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.lengths cols_lengths
    (d:=QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale) (e:=4096) (by decide +kernel) (by decide +kernel) ((3/62500):ℚ) (by norm_num) x
  simpa only [←mul_assoc,Int.cast_ofNat,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale] using defect_mass

theorem physical_left_error (A : Matrix K N ℝ)
    (unit : IsUnit (Aᵀ*A).det) (realop : Op (canonicalLeft A) (((141/100):ℚ):ℝ))
    (diff : Op (A-reference) (((967/500000):ℚ):ℝ)) :
    Op (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0-canonicalLeft A) (((11613416493/1562500000000):ℚ):ℝ) := by
  have lop : Op factor (((15/8):ℚ):ℝ) := by
    intro x
    simpa only [factor,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.bound_eq] using QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListLeftFactor.rounded_bound x
  have refop : Op (factor*referenceᵀ) (((21422/15625):ℚ):ℝ) := by rw [←left_identity]; exact left_op
  have defect : Op ((factor*referenceᵀ)*reference-1) (((3/62500):ℚ):ℝ) := by rw [←left_identity]; exact left_defect
  have result := NormalGram.GenericProjectedInverse.rounded_left_error A reference factor unit
    (((141/100):ℚ):ℝ) (((21422/15625):ℚ):ℝ) (((15/8):ℚ):ℝ)
    (((967/500000):ℚ):ℝ) (((3/62500):ℚ):ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    realop lop refop diff defect
  rw [←left_identity] at result
  convert result using 1; norm_num

#print axioms left_identity
#print axioms physical_left_error
run_cmd do
  for decl in [``left_identity,``rounding_bound,``left_op,``left_defect,``physical_left_error] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding
