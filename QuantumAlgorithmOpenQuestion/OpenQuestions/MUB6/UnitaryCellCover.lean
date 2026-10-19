import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryParameterization
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ClosedUniformBins
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Every U(2) matrix lies in an actual indexed closed uniform parameter cell.
All four indices have the prescribed finite bin counts, including the last bins. -/
theorem unitary_uniform_cell_cover
    (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hN : 0 < N) (hfour : 4 ∣ N)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ alpha t beta gamma : ℝ,
    ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
      V = unitaryCycles alpha t beta gamma ∧
      (ja.val : ℝ) / (N : ℝ) ≤ alpha ∧
      alpha ≤ ((ja.val : ℝ) + 1) / (N : ℝ) ∧
      (jt.val : ℝ) / (N : ℝ) ≤ t ∧
      t ≤ ((jt.val : ℝ) + 1) / (N : ℝ) ∧
      (jb.val : ℝ) / (N : ℝ) ≤ beta ∧
      beta ≤ ((jb.val : ℝ) + 1) / (N : ℝ) ∧
      (jc.val : ℝ) / (N : ℝ) ≤ gamma ∧
      gamma ≤ ((jc.val : ℝ) + 1) / (N : ℝ) ∧
      |2 * Real.pi * (alpha - ((ja.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
        Real.pi / (N : ℝ) ∧
      |2 * Real.pi * (t - ((jt.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
        Real.pi / (N : ℝ) ∧
      |2 * Real.pi * (beta - ((jb.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
        Real.pi / (N : ℝ) ∧
      |2 * Real.pi * (gamma - ((jc.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
        Real.pi / (N : ℝ) := by
  obtain ⟨m, hm⟩ := hfour
  have hHalfPositive : 0 < N / 2 := by omega
  have hQuarterPositive : 0 < N / 4 := by omega
  have hHalfNat : N / 2 * 2 = N := by omega
  have hQuarterNat : N / 4 * 4 = N := by omega
  have hNReal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHalfReal : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by
    exact_mod_cast hHalfNat
  have hQuarterReal : ((N / 4 : ℕ) : ℝ) * 4 = (N : ℝ) := by
    exact_mod_cast hQuarterNat
  have hHalfRatio : ((N / 2 : ℕ) : ℝ) / (N : ℝ) = 1 / 2 := by
    apply (div_eq_iff (ne_of_gt hNReal)).2
    linarith [hHalfReal]
  have hQuarterRatio : ((N / 4 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 := by
    apply (div_eq_iff (ne_of_gt hNReal)).2
    linarith [hQuarterReal]
  obtain ⟨alpha, t, beta, gamma, ha0, haMax, ht0, htMax,
    hb0, hbMax, hc0, hcMax, hRepresentation⟩ := unitary_closed_parameterization V hV
  have haTop : alpha ≤ ((N / 2 : ℕ) : ℝ) / (N : ℝ) := by
    rw [hHalfRatio]
    exact haMax
  have htTop : t ≤ ((N / 4 : ℕ) : ℝ) / (N : ℝ) := by
    rw [hQuarterRatio]
    exact htMax
  have hbTop : beta ≤ (N : ℝ) / (N : ℝ) := by
    rw [div_self (ne_of_gt hNReal)]
    exact hbMax
  have hcTop : gamma ≤ (N : ℝ) / (N : ℝ) := by
    rw [div_self (ne_of_gt hNReal)]
    exact hcMax
  obtain ⟨ja, haLower, haUpper, haRadius⟩ :=
    closed_uniform_bin_cover N (N / 2) alpha hN hHalfPositive ha0 haTop
  obtain ⟨jt, htLower, htUpper, htRadius⟩ :=
    closed_uniform_bin_cover N (N / 4) t hN hQuarterPositive ht0 htTop
  obtain ⟨jb, hbLower, hbUpper, hbRadius⟩ :=
    closed_uniform_bin_cover N N beta hN hN hb0 hbTop
  obtain ⟨jc, hcLower, hcUpper, hcRadius⟩ :=
    closed_uniform_bin_cover N N gamma hN hN hc0 hcTop
  exact ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hRepresentation,
    haLower, haUpper, htLower, htUpper, hbLower, hbUpper, hcLower, hcUpper,
    haRadius, htRadius, hbRadius, hcRadius⟩

end QuantumAlgorithm.OpenQuestions.MUB6
