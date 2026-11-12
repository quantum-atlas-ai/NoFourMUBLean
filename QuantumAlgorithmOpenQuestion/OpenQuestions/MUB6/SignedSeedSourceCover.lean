import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedCellCover
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-! The accepted mixing filter is fed by the actual shared-phase generator.
Every exact completion in the closed seed ball is retained by a surviving cell.
This does not exclude the entire seed or any arbitrary four-basis family. -/
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QatlibDev.OpenQuestions.MUB6.SignedSeed

/-- No guessed inverse, polar, comparison distance or angular cell is an input. -/
theorem actual_source_covered_by_surviving_cells
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ*H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H*Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k^2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2*Real.pi*(((ja.val : ℝ)+1/2)/256)) (mixAngle jt)
        (2*Real.pi*(((jb.val : ℝ)+1/2)/256))
        (2*Real.pi*(((jc.val : ℝ)+1/2)/256))
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison U) < 1/8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖+1/32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := budget_small (1/32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1) signs signs s (1/32) 2 2
    K K G G 256 (by norm_num) signs_unit signs_unit (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow K_gram K_gram B_kernel B_inverse range_projection
    (by rw [C_star]; exact range_projection)
    (by rw [G_norm]) (by rw [G_norm])
  have hq : (1/32 : ℝ)^2*(1+(Astar^2+6)/(2 : ℝ)^2)<6 := by
    simpa only [show (2 : ℝ)^2=4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2*Real.pi*(((ja.val : ℝ)+1/2)/256)
  let b := 2*Real.pi*(((jb.val : ℝ)+1/2)/256)
  let c := 2*Real.pi*(((jc.val : ℝ)+1/2)/256)
  let U := unitaryRadianMatrix a (mixAngle jt) b c
  have heq : mixAngle jt = 2*Real.pi*(((jt.val : ℝ)+1/2)/256) := by
    dsimp [mixAngle]; ring
  have hz' : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison U)
      ≤ budget (1/32) Astar := by
    simpa only [U, a, b, c, heq, comparison, budget, Astar,
      min_self, show (2 : ℝ)^2=4 by norm_num, mul_div_assoc, Nat.cast_ofNat] using hz
  have hd := hz'.trans_lt hb.2
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j)=1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hn : rejectMixing jt = false := by
    cases he : rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact rejected_cell_has_no_flat_completion jt he a b c (completionBlockD H) hf hd.le
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

end QatlibDev.OpenQuestions.MUB6.SignedSeed
#print axioms QatlibDev.OpenQuestions.MUB6.SignedSeed.actual_source_covered_by_surviving_cells
