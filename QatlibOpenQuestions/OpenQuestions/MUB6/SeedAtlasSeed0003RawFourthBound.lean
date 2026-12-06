module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthChecks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003QuadraticResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003PhysicalJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003ProjectedProductFourth
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericRawJetMass
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectedInverse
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
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
open NormalGram (K N)
open NormalGram.Seed0 (Op length canonicalLeft)
open ExactCenterGram (H6 weighted normalJac)
open QuadraticProposal (secondWeight)
open ForcedCompletion.Seed3 (centerBox)
open FirstHessian.Seed3
open ExactCenterGram.Seed3.JacobianMass (true_inverse_norm true_left_error)

noncomputable def roundedReal : Matrix K (Fin 256) ℝ :=
  RoundedGramCertificate.realMatrix rounded roundingScale

noncomputable def projectedReal : Matrix N (Fin 256) ℝ :=
  RoundedGramCertificate.realMatrix QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.cert.toCert.numerator roundingScale

noncomputable def scaledCoeff (m : H6) (i : K) (j : Fin 256) : ℝ :=
  ∑ k, (((2:ℝ)^62*secondWeight m i k)*(mixedNum i k j:ℝ) +
    ((2:ℝ)^62*weighted m i k)*(pureNum i k j:ℝ))

noncomputable def rawCoeff (m : H6) : Matrix K (Fin 256) ℝ :=
  fun i j => scaledCoeff m i j/(coefficientScale:ℝ)

private theorem scaled_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j))
    (i : K) (j : Fin 256) : |scaledCoeff m i j-(midNum i j:ℝ)| ≤ (radNum i j:ℝ) := by
  have eq : scaledCoeff m i j-(midNum i j:ℝ)=
      ∑ k, ((((2:ℝ)^62*secondWeight m i k)-(secondNum i k:ℝ))*(mixedNum i k j:ℝ) +
        (((2:ℝ)^62*weighted m i k)-(weightNum i k:ℝ))*(pureNum i k j:ℝ)) := by
    simp only [scaledCoeff,midNum,Int.cast_sum,Int.cast_mul,Int.cast_add,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [radNum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,Int.cast_abs,Int.cast_add,
    Finset.mul_sum,mul_add]
  apply Finset.sum_le_sum
  intro k _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have a := scaled_weights m box i k
  simpa only [mul_assoc] using add_le_add
    (mul_le_mul_of_nonneg_right a.1 (abs_nonneg (mixedNum i k j:ℝ)))
    (mul_le_mul_of_nonneg_right a.2 (abs_nonneg (pureNum i k j:ℝ)))


theorem raw_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (rawCoeff m-roundedReal) (((327/1000000):ℚ):ℝ) := by
  have hs : 0 < coefficientScale := by norm_num [coefficientScale,uDen]
  have hq : 0 < roundingScale := by norm_num [roundingScale]
  have entry (i : K) (j : Fin 256) :
      |(coefficientScale:ℝ)*rawCoeff m i j-(midNum i j:ℝ)| ≤ (radNum i j:ℝ) := by
    have sc : (coefficientScale:ℝ)≠0 := by exact_mod_cast hs.ne'
    change |(coefficientScale:ℝ)*(scaledCoeff m i j/(coefficientScale:ℝ))-(midNum i j:ℝ)|≤_
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ sc]
    exact scaled_error m box i j
  have mass : ((∑ i, ∑ j,errorNum i j^2 : ℤ):ℚ) ≤
      (((327/1000000):ℚ)*((roundingScale:ℚ)*(coefficientScale:ℚ)))^2 := by
    have h : ((∑ i,∑ j,errorNum i j^2 : ℤ):ℚ)*(1000000:ℚ)^2 ≤
        (327:ℚ)^2*((roundingScale:ℚ)*(coefficientScale:ℚ))^2 := by exact_mod_cast mass_checked
    have hh : ((∑ i,∑ j,errorNum i j^2 : ℤ):ℚ) ≤
        ((327/1000000):ℚ)^2*((roundingScale:ℚ)*(coefficientScale:ℚ))^2 := by
      linarith only [h]
    simpa only [mul_pow] using hh
  exact GenericRawJetMass.rounded_mass (rawCoeff m) midNum radNum rounded errorNum
    hs hq (327/1000000) (by norm_num) entry error_binding mass

theorem rounded_bound (x : Fin 256 → ℝ) :
    length (roundedReal*ᵥx) ≤ (((684/125):ℚ):ℝ)*length x := by
  have hd : QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListRawFourth.cert.toCert.denominator = roundingScale := rfl
  simpa only [roundedReal,rounded,hd,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListRawFourth.bound_eq] using
    QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListRawFourth.rounded_bound x

theorem projected_bound (x : Fin 256 → ℝ) :
    length (projectedReal*ᵥx) ≤ (((4471/1000):ℚ):ℝ)*length x := by
  have hd : QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.cert.toCert.denominator = roundingScale := rfl
  simpa only [projectedReal,hd,QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.bound_eq] using
    QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.rounded_bound x

theorem physical_projected_operator (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (canonicalLeft (normalJac m)*rawCoeff m) (((881279918678087/195312500000000):ℚ):ℝ) := by
  let W := canonicalLeft (normalJac m)
  let W0 := QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0
  have we : Op (W-W0) (((11613416493/1562500000000):ℚ):ℝ) := by
    intro x
    have he := true_left_error m box x
    have eq : W-W0=-(W0-W) := by abel
    rw [eq,Matrix.neg_mulVec]
    simpa only [length,NormalGram.Seed0.energy,Pi.neg_apply,neg_sq,W,W0] using he
  have result := NormalGram.GenericProjectedInverse.projected_operator W W0 (rawCoeff m) roundedReal projectedReal
    (((141/100):ℚ):ℝ) (((11613416493/1562500000000):ℚ):ℝ) (((684/125):ℚ):ℝ) (((327/1000000):ℚ):ℝ) (((4471/1000):ℚ):ℝ) (((21/1000000):ℚ):ℝ) (by norm_num) (by norm_num)
    (true_inverse_norm m box) we rounded_bound (raw_error m box) projected_bound
    (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.Fourth.product_bound)
  have eq : (((4471/1000):ℚ):ℝ)+(((21/1000000):ℚ):ℝ)+(((141/100):ℚ):ℝ)*(((327/1000000):ℚ):ℝ)+(((11613416493/1562500000000):ℚ):ℝ)*(((684/125):ℚ):ℝ) = (((881279918678087/195312500000000):ℚ):ℝ) := by norm_num
  rw [eq] at result
  exact result

#print axioms raw_error
#print axioms physical_projected_operator
run_cmd do
  for decl in [``raw_error,``physical_projected_operator] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
