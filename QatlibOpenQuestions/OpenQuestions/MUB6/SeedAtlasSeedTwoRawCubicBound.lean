module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicChecks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoQuadraticResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericSpectralDefect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
open NormalGram (K N)
open NormalGram.Seed0 (length length_add length_nonneg)
open ExactCenterGram (H6 weighted)
open QuadraticProposal (secondWeight)
open ForcedCompletion.Seed2 (centerBox)
open FirstTangent (magnitude)

noncomputable def roundedReal : Matrix K (Fin 64) ℝ :=
  fun i j => (rounded i j:ℝ)/(roundingScale:ℝ)
noncomputable def factorReal : Matrix K K ℝ :=
  fun i j => (factor i j:ℝ)/(roundingScale:ℝ)

private theorem dot_scaled {n : ℕ} (a : Matrix K (Fin n) ℤ) (i j : K) :
    (∑ k, ((a i k:ℝ)/(roundingScale:ℝ))*((a j k:ℝ)/(roundingScale:ℝ))) =
      ((∑ k,a i k*a j k:ℤ):ℝ)/(roundingScale:ℝ)^2 := by
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem gram_binding (i j : K) :
    (roundedReal*roundedRealᵀ + factorReal*factorRealᵀ -
       (161/50:ℝ)^2 • (1:Matrix K K ℝ)) i j =
      (gramDefect i j:ℝ)/(2500*(roundingScale:ℝ)^2) := by
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,roundedReal,factorReal,dot_scaled,
    gramDefect,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  by_cases e : i=j <;> simp [e,roundingScale] <;> ring

theorem gram_entry_bound (i j : K) :
    |(roundedReal*roundedRealᵀ+factorReal*factorRealᵀ -
       (161/50:ℝ)^2 • (1:Matrix K K ℝ)) i j| ≤ 1/100000 := by
  rw [gram_binding,abs_div,abs_of_pos (show (0:ℝ)<2500*(roundingScale:ℝ)^2 by norm_num [roundingScale])]
  apply (div_le_iff₀ (show (0:ℝ)<2500*(roundingScale:ℝ)^2 by norm_num [roundingScale])).mpr
  have t : (100000:ℤ)*|gramDefect i j|≤2500*roundingScale^2 :=
    of_decide_eq_true (all_gram i j)
  have r : (100000:ℝ)*|(gramDefect i j:ℝ)|≤2500*(roundingScale:ℝ)^2 := by exact_mod_cast t
  linarith only [r]

theorem rounded_operator (x : Fin 64 → ℝ) : length (roundedReal*ᵥx) ≤ (323/100:ℝ)*length x :=
  GenericSpectralDefect.spectral_operator roundedReal factorReal (161/50) (323/100) (1/100000)
    (by norm_num) (by norm_num) (by norm_num) gram_entry_bound (by norm_num) x

noncomputable def scaledCoeff (m : H6) (i : K) (j : Fin 64) : ℝ :=
  ∑ k, (((2:ℝ)^62*secondWeight m i k)*(mixedNum i k j:ℝ) +
    ((2:ℝ)^62*weighted m i k)*(pureNum i k j:ℝ))

noncomputable def rawCoeff (m : H6) : Matrix K (Fin 64) ℝ :=
  fun i j => scaledCoeff m i j/(cubicScale:ℝ)

private theorem scaled_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j))
    (i : K) (j : Fin 64) : |scaledCoeff m i j-(midNum i j:ℝ)| ≤ (radNum i j:ℝ) := by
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

theorem entry_bound (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j))
    (i : K) (j : Fin 64) : |rawCoeff m i j-roundedReal i j| ≤ 1/40000 := by
  have q : (0:ℝ)<roundingScale := by norm_num [roundingScale]
  have s : (0:ℝ)<cubicScale := by norm_num [cubicScale,uDen]
  have check : (40000:ℤ)*(|roundingScale*midNum i j-rounded i j*cubicScale|+
      roundingScale*radNum i j) ≤ roundingScale*cubicScale := of_decide_eq_true (all_round i j)
  have bound : (40000:ℝ)*(|(roundingScale:ℝ)*(midNum i j:ℝ)-(rounded i j:ℝ)*(cubicScale:ℝ)|+
      (roundingScale:ℝ)*(radNum i j:ℝ)) ≤ (roundingScale:ℝ)*(cubicScale:ℝ) := by exact_mod_cast check
  rw [rawCoeff,roundedReal,show scaledCoeff m i j/(cubicScale:ℝ)-(rounded i j:ℝ)/(roundingScale:ℝ) =
      ((roundingScale:ℝ)*(scaledCoeff m i j-(midNum i j:ℝ))+
       ((roundingScale:ℝ)*(midNum i j:ℝ)-(rounded i j:ℝ)*(cubicScale:ℝ)))/
       ((roundingScale:ℝ)*(cubicScale:ℝ)) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos q s)]
  apply (div_le_iff₀ (mul_pos q s)).mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos q]
  have a := mul_le_mul_of_nonneg_left (scaled_error m box i j) q.le
  linarith only [a,bound]

theorem raw_gap (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    magnitude (rawCoeff m-roundedReal) ≤ 1/800 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · change (∑ j : Fin 64, ∑ i : K, (rawCoeff m i j-roundedReal i j)^2) ≤ _
    calc
      _ ≤ ∑ j : Fin 64, ∑ i : K, (1/40000:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq).mpr (by simpa only [abs_of_nonneg (show (0:ℝ)≤1/40000 by norm_num)] using entry_bound m box i j)
      _ ≤ _ := by norm_num [K]

theorem raw_operator (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j))
    (x : Fin 64 → ℝ) : length (rawCoeff m*ᵥx) ≤ (323/100+1/800:ℝ)*length x := by
  have split : rawCoeff m*ᵥx = roundedReal*ᵥx+(rawCoeff m-roundedReal)*ᵥx := by
    rw [Matrix.sub_mulVec]; abel
  have gap := (GenericQuadratic.matrix_directions (rawCoeff m-roundedReal) x).trans
    (mul_le_mul_of_nonneg_right (raw_gap m box) (length_nonneg _))
  calc
    _ = length (roundedReal*ᵥx+(rawCoeff m-roundedReal)*ᵥx) := by rw [split]
    _ ≤ length (roundedReal*ᵥx)+length ((rawCoeff m-roundedReal)*ᵥx) := length_add _ _
    _ ≤ (323/100:ℝ)*length x+(1/800:ℝ)*length x := add_le_add (rounded_operator x) gap
    _ = _ := by ring

#print axioms raw_operator
run_cmd do
  for decl in [``rounded_operator,``entry_bound,``raw_operator] do
    for a in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
