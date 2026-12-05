import NoFourMUBs.StageC.Assembly
import NoFourMUBs.Invariance
import Hadamard6.TaoAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoFlatPhases
import Lean.Util.CollectAxioms

/-! Identify all complex Tao columns and transfer the unbiased-basis obstruction to the released quartet predicate. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.TaoColumns
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6 TaoLinearEdge TaoRefined
open QatlibDev.OpenQuestions.MUB6.TaoGram

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private theorem third : phasor (1/3) = NoFourMUBs.standardOmega := by
  have arg : Complex.I * ((2 * Real.pi * (1/3) : ℝ) : ℂ) =
      ((Real.pi - Real.pi/3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold phasor
  rw [arg]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num [NoFourMUBs.standardOmega]
  · rw [Complex.exp_ofReal_mul_I_im,Real.sin_pi_sub,Real.sin_pi_div_three]
    rfl

private theorem powers (n : ℕ) : phasor ((n : ℝ)/3) = NoFourMUBs.standardOmega ^ n := by
  induction n with
  | zero => simp [phasor]
  | succ n ih => rw [Nat.cast_succ,add_div,phasor_add,ih,third,pow_succ]

/-- Equality of the original matrix entries, including the phase sign and both index orders. -/
theorem entry (i j : I6) :
    taoMatrix NoFourMUBs.standardOmega i j = phasor ((exponent (ix i) (ix j) : ℝ)/3) := by
  have entries (x y : I6) : taoMatrix NoFourMUBs.standardOmega x y =
      NoFourMUBs.standardOmega ^ (exponent (ix x) (ix y)).toNat := by
    rcases x with x|x <;> rcases y with y|y <;> fin_cases x <;> fin_cases y <;>
      simp [taoMatrix,exponent,ix,finSumFinEquiv]
  have nonneg : ∀ x y : Fin 6, 0 ≤ exponent x y := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  have cast : (((exponent (ix i) (ix j)).toNat : ℕ) : ℝ) = (exponent (ix i) (ix j) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (nonneg (ix i) (ix j))
  rw [entries,← powers,cast]

/-- Reindexing a truly unbiased column yields the physical predicate used by the Tao grid. -/
theorem unbiased {w : I6 → ℂ} (h : ColUnb (taoMatrix NoFourMUBs.standardOmega) w) :
    ColumnUnbiased (fun i => w (ix.symm i)) := by
  intro c
  have hz (j : I6) : phasor ((exponent (ix j) c : ℝ)/3) = taoMatrix NoFourMUBs.standardOmega j (ix.symm c) := by
    simpa only [ix.apply_symm_apply] using (entry j (ix.symm c)).symm
  rw [Complex.normSq_eq_norm_sq,← ix.sum_comp (fun i => star (phasor ((exponent i c : ℝ)/3)) * w (ix.symm i))]
  simp only [ix.symm_apply_apply,hz]
  exact h (ix.symm c)

private theorem standard_suffices (standard : ¬ QuartetEdge (taoMatrix NoFourMUBs.standardOmega)) :
    ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H := by
  rintro H _ ⟨ω,hω,equiv⟩ h
  have hT := quartetEdge_of_equivalent equiv h
  rcases NoFourMUBs.primitiveCubicPhase_eq_standard_or_sq hω with root | square
  · exact standard (root ▸ hT)
  · have conj : ω = (starRingEnd ℂ) NoFourMUBs.standardOmega :=
      square.trans (primitiveCubicPhase_star NoFourMUBs.standardOmega_isPrimitiveCubicPhase).symm
    have eqConj (z : ℂ) : conjM (taoMatrix z) = taoMatrix ((starRingEnd ℂ) z) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> simp [conjM,taoMatrix]
    have hc := quartetEdge_conjM hT
    rw [eqConj,conj] at hc
    exact standard (by simpa using hc)

/-- The concrete standard representative and its conjugate orbit inherit the physical six-column obstruction. -/
theorem orbit (noBasis : ∀ w : Fin 6 → Fin 6 → ℂ, (∀ i j, ‖w i j‖ = 1) →
    (∀ i, ColumnUnbiased (w i)) → ¬ ∀ i j, i ≠ j → ∑ t, star (w i t) * w j t = 0) :
    ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H := by
  apply standard_suffices
  rintro ⟨K, _, hK, _, u1, _, ut, _, _⟩
  let w := fun i j : Fin 6 => scol K (ix.symm i) (ix.symm j)
  apply noBasis w (fun i j => flat_scol u1 (ix.symm i) (ix.symm j))
    (fun i => unbiased (colUnb_scol ut (ix.symm i)))
  intro i j hij
  rw [← ix.sum_comp (fun t => star (w i t) * w j t)]
  simpa only [w,ix.symm_apply_apply,ip] using orth_scol hK (ix.symm.injective.ne hij)

#print axioms orbit
run_cmd do
  for ax in ← Lean.collectAxioms ``orbit do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.TaoColumns
