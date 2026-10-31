import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCycleRadianBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellTaylor
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Every unitary matrix has actual finite cell indices and radian offsets
with both exact Frobenius Taylor estimates at that cell's midpoint. -/
theorem unitary_uniform_cell_taylor_cover
    (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hN : 0 < N) (hfour : 4 ∣ N)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
    ∃ x y z w : ℝ,
      |x| ≤ Real.pi / (N : ℝ) ∧ |y| ≤ Real.pi / (N : ℝ) ∧
      |z| ≤ Real.pi / (N : ℝ) ∧ |w| ≤ Real.pi / (N : ℝ) ∧
      let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
      let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
      let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
      let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
      V = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - unitaryRadianMatrix A T B G) ≤
        Real.sqrt 6 * (Real.pi / (N : ℝ)) ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (V - unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
        Real.sqrt 42 / 2 * (Real.pi / (N : ℝ)) ^ 2 := by
  obtain ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hRepresentation,
    _, _, _, _, _, _, _, _, ha, ht, hb, hg⟩ :=
    unitary_uniform_cell_cover N V hN hfour hV
  let midpoint (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / (N : ℝ)
  let A := 2 * Real.pi * midpoint ja.val
  let T := 2 * Real.pi * midpoint jt.val
  let B := 2 * Real.pi * midpoint jb.val
  let G := 2 * Real.pi * midpoint jc.val
  let x := 2 * Real.pi * (alpha - midpoint ja.val)
  let y := 2 * Real.pi * (t - midpoint jt.val)
  let z := 2 * Real.pi * (beta - midpoint jb.val)
  let w := 2 * Real.pi * (gamma - midpoint jc.val)
  have hA : A + x = 2 * Real.pi * alpha := by dsimp only [A, x]; ring
  have hT : T + y = 2 * Real.pi * t := by dsimp only [T, y]; ring
  have hB : B + z = 2 * Real.pi * beta := by dsimp only [B, z]; ring
  have hG : G + w = 2 * Real.pi * gamma := by dsimp only [G, w]; ring
  have hActual : V = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) := by
    rw [hA, hT, hB, hG]
    exact hRepresentation.trans (unitary_cycles_radian alpha t beta gamma)
  have hRadius : 0 ≤ Real.pi / (N : ℝ) :=
    div_nonneg Real.pi_pos.le (Nat.cast_nonneg N)
  have hTaylor := unitary_radian_cell_taylor A T B G x y z w
    (Real.pi / (N : ℝ)) hRadius ha ht hb hg
  refine ⟨ja, jt, jb, jc, x, y, z, w, ha, ht, hb, hg, ?_⟩
  change V = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) ∧ _
  exact ⟨hActual, by simpa only [← hActual] using hTaylor.1,
    by simpa only [← hActual] using hTaylor.2⟩

end QuantumAlgorithm.OpenQuestions.MUB6
