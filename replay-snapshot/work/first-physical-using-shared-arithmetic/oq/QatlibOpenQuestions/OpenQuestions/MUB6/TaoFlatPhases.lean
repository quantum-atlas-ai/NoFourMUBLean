module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoMatrixExponents
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Lean.Util.CollectAxioms

/-!
# Arbitrary flat vectors unbiased to the Tao columns and the genuine terminal list

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined

open TaoLinearEdge
open QatlibDev.OpenQuestions.MUB6.TaoGram

/-- The unnormalized inner products with the six original cubic-phase Tao columns. -/
def ColumnUnbiased (w : Fin 6 → ℂ) : Prop :=
  ∀ c : Fin 6, Complex.normSq (∑ i : Fin 6,
    star (phasor ((exponent i c : ℝ)/3)) * w i) = 6

private theorem unit_cycle (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ phasor u = z := by
  let t := z.arg/(2*Real.pi)
  have twoPi : 0 < 2*Real.pi := by positivity
  have eqt : 2*Real.pi*t = z.arg := by dsimp [t]; field_simp
  have hz' : phasor t = z := by
    rw [phasor, eqt, mul_comm]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have htlo : -1 ≤ t := by
    apply (le_div_iff₀ twoPi).mpr
    linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  have hthi : t ≤ 1 := by
    apply (div_le_iff₀ twoPi).mpr
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  by_cases hsign : 0 ≤ t
  · exact ⟨t, hsign, hthi, hz'⟩
  · have one : phasor (1 : ℝ) = 1 := by simpa using phasor_int (1 : ℤ)
    exact ⟨t+1, by linarith, by linarith, by rw [phasor_add, hz', one, mul_one]⟩

theorem source_gram_exponent : ∀ c : Fin 6, ∀ i : Fin 5, TaoM12.sourceExponent c i = exponent i.succ c := by decide +kernel

/-- Extract the global phase and the five cycles of an arbitrary unit-modulus, genuinely unbiased vector. -/
theorem phases_of_vector (w : Fin 6 → ℂ) (flat : ∀ i, ‖w i‖ = 1) (ub : ColumnUnbiased w) :
    ∃ u : Fin 5 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ UnbiasedPhases u ∧
      ∀ i : Fin 5, w i.succ = w 0 * phasor (u i) := by
  have nonzero : w 0 ≠ 0 := by intro he; simpa [he] using flat 0
  have unit (i : Fin 5) : ‖w i.succ / w 0‖ = 1 := by simp [flat]
  choose u hlo hhi repr using fun i => unit_cycle (w i.succ / w 0) (unit i)
  have forms (i : Fin 5) : w i.succ = w 0 * phasor (u i) := by rw [repr i]; field_simp
  refine ⟨u, fun i => ⟨hlo i, hhi i⟩, ?_, forms⟩
  intro c
  have row0 : ∀ j : Fin 6, exponent 0 j = 0 := by decide +kernel
  have z0 : phasor 0 = 1 := by simpa using phasor_int (0 : ℤ)
  have term (i : Fin 5) :
      star (phasor ((exponent i.succ c : ℝ)/3)) * w i.succ =
      w 0 * phasor (u i - (TaoM12.sourceExponent c i : ℝ)/3) := by
    have e : TaoM12.sourceExponent c i = exponent i.succ c := source_gram_exponent c i
    rw [forms, star_phasor, e]
    calc
      phasor (-((exponent i.succ c : ℝ)/3)) * (w 0 * phasor (u i)) =
          w 0 * (phasor (u i) * phasor (-((exponent i.succ c : ℝ)/3))) := by ring
      _ = _ := by rw [← phasor_add]; rfl
  have eqsum : (∑ i : Fin 6, star (phasor ((exponent i c : ℝ)/3)) * w i) =
      w 0 * (1 + ∑ i : Fin 5, phasor (u i - (TaoM12.sourceExponent c i : ℝ)/3)) := by
    rw [Fin.sum_univ_succ]
    simp only [row0, Int.cast_zero, zero_div, z0, star_one, one_mul, term, mul_add, mul_one, Finset.mul_sum]
  have hnorm : Complex.normSq (w 0) = 1 := by rw [Complex.normSq_eq_norm_sq, flat]; norm_num
  have h := ub c
  rwa [eqsum, Complex.normSq_mul, hnorm, one_mul] at h

run_cmd do
  for a in ← Lean.collectAxioms ``phases_of_vector do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
