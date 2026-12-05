import NoFourMUBs.X.Main
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.X
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC

/-- Bounding the distance to any explicit Fourier tangent bounds the normal component in the original frame. -/
theorem tube_displacement {P : RMat6} {ρ ε n0 rH n rcol rF : ℝ}
    (hPF : frob (PF - P) ≤ ε) (hρ : 0 ≤ ρ) (hn : n0 + ε ≤ n)
    (hrH : ρ + ε ≤ rH) (hrF : ρ + ε ≤ rF)
    (hcol : (ρ + ε) ^ 2 ≤ 3 * (rcol - n) ^ 2) (hcn : n ≤ rcol)
    {δ : RMat6} (hδ : IsHorizontal δ) (hδρ : frob δ ≤ ρ)
    (hfit : ∃ a, frob (δ - tang V a) ≤ n0) :
    let Δ := (1/(2*Real.pi)) • hor (PF + δ - P)
    Equivalent (phaseMat (PF + δ)) (E ((1/(2*Real.pi)) • P + Δ)) ∧
      Admissible V (rH/(2*Real.pi)) (n/(2*Real.pi)) (rcol/(2*Real.pi)) (rF/(2*Real.pi)) Δ := by
  set δ' := hor (PF + δ - P)
  have hε0 : 0 ≤ ε := (frob_nonneg _).trans hPF
  -- the displacement at `P`
  have heq : Equivalent (phaseMat (P + δ')) (phaseMat (PF + δ)) := by
    have h := phaseMat_equivalent_add_hor P (PF + δ - P)
    rwa [add_sub_cancel] at h
  have hδ'h : IsHorizontal δ' := hor_isHorizontal _
  have hδ'ρ : frob δ' ≤ ρ + ε := by
    have e : PF + δ - P = δ + (PF - P) := by abel
    rw [show δ' = δ + hor (PF - P) by rw [show δ' = hor (PF + δ - P) from rfl, e, hor_add, hor_eq_self hδ]]
    exact (frob_add_le _ _).trans (add_le_add hδρ ((frob_hor_le _).trans hPF))
  -- the split and the bounds
  obtain ⟨w, ν, hs, hνh, hνT, hw, hsum, hcolT⟩ := frame_split δ' hδ'h
  have hss : ∀ Y : RMat6, frob Y ^ 2 = sumsq Y := fun Y => by rw [frob_eq_sqrt, Real.sq_sqrt (sumsq_nonneg Y)]
  have hfT : frob (tang V w) ≤ ρ + ε := by
    have : frob (tang V w) ^ 2 ≤ frob δ' ^ 2 := by rw [hss, hss]; linarith [sumsq_nonneg ν]
    exact (abs_le_of_sq_le_sq' (this.trans (pow_le_pow_left₀ (frob_nonneg _) hδ'ρ 2)) (by linarith)).2
  have hwn : wnorm w ≤ ρ + ε := by
    have h1 : wnorm w ^ 2 ≤ frob (tang V w) ^ 2 := by rw [hss]; exact hw
    exact (abs_le_of_sq_le_sq' (h1.trans (pow_le_pow_left₀ (frob_nonneg _) hfT 2)) (by linarith)).2
  have hνn : frob ν ≤ n := by
    obtain ⟨a,ha⟩ := hfit
    have err : δ' - tang V a = (δ-tang V a) + hor (PF-P) := by
      have e : PF+δ-P = δ+(PF-P) := by abel
      rw [show δ' = hor (PF+δ-P) from rfl,e,hor_add,hor_eq_self hδ]
      abel
    have hb : frob (δ'-tang V a) ≤ n := by
      rw [err]
      exact (frob_add_le _ _).trans ((add_le_add ha ((frob_hor_le _).trans hPF)).trans hn)
    have ortho : ∑ i, ∑ j, (tang V w - tang V a) i j * ν i j = 0 := by
      simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,inner_tang,hνT,mul_zero,Finset.sum_const_zero,sub_self]
    have split : δ' - tang V a = (tang V w - tang V a) + ν := by rw [hs]; abel
    refine (frob_le_of_sumsq_le ?_).trans hb
    rw [split,sumsq_add_of_orth ortho]
    linarith [sumsq_nonneg (tang V w - tang V a)]
  have hcolδ : ∀ i, colnorm δ' i ≤ rcol := by
    intro i
    have hT : colnorm (tang V w) i ≤ (ρ + ε) / Real.sqrt 3 := by
      have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
      rw [le_div_iff₀ h3]
      have hsq : (colnorm (tang V w) i * Real.sqrt 3) ^ 2 ≤ (ρ + ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), colnorm, vnorm,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have := hcolT i
        have h4 : sumsq (tang V w) ≤ (ρ + ε) ^ 2 := by rw [← hss]; exact pow_le_pow_left₀ (frob_nonneg _) hfT 2
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
    have hr : (ρ + ε) / Real.sqrt 3 ≤ rcol - n := by
      have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
      rw [div_le_iff₀ h3]
      have : (ρ + ε) ^ 2 ≤ ((rcol - n) * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
      exact (abs_le_of_sq_le_sq' this (by positivity)).2
    calc colnorm δ' i ≤ colnorm (tang V w) i + colnorm ν i := by rw [hs]; exact colnorm_add_le _ _ _
      _ ≤ (ρ + ε) / Real.sqrt 3 + frob ν := add_le_add hT (colnorm_le_frob _ _)
      _ ≤ rcol := by linarith
  -- admissible in cycles
  have hpi := Real.pi_pos
  set c := 1 / (2 * Real.pi)
  have hc0 : 0 < c := by positivity
  have hcabs : |c| = c := abs_of_pos hc0
  have hdiv : ∀ x, x / (2 * Real.pi) = c * x := fun x => by simp only [c]; ring
  have hadm : Admissible V (rH / (2 * Real.pi)) (n / (2 * Real.pi)) (rcol / (2 * Real.pi)) (rF / (2 * Real.pi))
      (c • δ') := by
    refine ⟨⟨fun k => c * w k, c • ν, ?_, ?_, ?_⟩, fun i => ?_, ?_⟩
    · rw [hs]; simp only [tang, smul_add, Finset.smul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    · have : Real.sqrt (∑ k, (c * w k) ^ 2) = c * wnorm w := by
        simp only [mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0.le]; rfl
      rw [this, hdiv]; exact mul_le_mul_of_nonneg_left (hwn.trans hrH) hc0.le
    · rw [frob_smul, hcabs, hdiv]; exact mul_le_mul_of_nonneg_left hνn hc0.le
    · rw [colnorm_smul, hcabs, hdiv]; exact mul_le_mul_of_nonneg_left (hcolδ i) hc0.le
    · rw [frob_smul, hcabs, hdiv]; exact mul_le_mul_of_nonneg_left (hδ'ρ.trans hrF) hc0.le
  have same : phaseMat (P+δ') = E (c • P + c • δ') := by rw [phaseMat_eq_E,smul_add]
  exact ⟨same ▸ equivalent_symm heq,hadm⟩

#print axioms tube_displacement
run_cmd do
  for ax in ← Lean.collectAxioms ``tube_displacement do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.X
