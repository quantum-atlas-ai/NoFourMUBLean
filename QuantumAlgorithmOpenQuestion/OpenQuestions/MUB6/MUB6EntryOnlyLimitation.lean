import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CoverCertificate
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Why entry-norm subdivision alone cannot prove the MUB6 exclusion

An exact point survives every entry-only leaf rule. It is not a unitary triple.
The result rules out this incomplete search strategy, not the MUB6 theorem.
-/

namespace QuantumAlgorithm.MUBCover



noncomputable def flatEntry : ℂ := ⟨Real.sqrt ((1 : ℝ) / 6), 0⟩

/-- An exact witness to the relaxed single-entry equation. -/
theorem flatEntry_normSq : Complex.normSq flatEntry = (1 : ℝ) / 6 := by
  simpa [flatEntry, Complex.normSq_apply, pow_two] using
    (Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 6 by norm_num))

noncomputable def flatCoordinates (p : Coordinate) : ℝ :=
  if p.2 then flatEntry.im else flatEntry.re

/-- The relaxed point is inside the same full root used for the original model. -/
theorem root_contains_flat : root.Contains flatCoordinates := by
  intro ⟨e, part⟩
  obtain ⟨hr, hi⟩ := components_le_half flatEntry flatEntry_normSq
  cases part
  · simpa [root, flatCoordinates, neg_div] using (abs_le.mp hr)
  · simpa [root, flatCoordinates, neg_div] using (abs_le.mp hi)

/-- No entry-only leaf can reject a box containing the relaxed exact point. -/
theorem rejectEntry_ne_true_of_contains_flat (b : Box Coordinate) (e : Entry)
    (hb : b.Contains flatCoordinates) : rejectEntry b e ≠ true := by
  intro hc
  have hr := midpoint_bound (b.lower (e, false)) (b.upper (e, false))
    (flatCoordinates (e, false)) (hb (e, false)).1 (hb (e, false)).2
  have hi := midpoint_bound (b.lower (e, true)) (b.upper (e, true))
    (flatCoordinates (e, true)) (hb (e, true)).1 (hb (e, true)).2
  exact (ComplexBox.rejectsUnbiased6TranslatedEither_sound hc flatEntry hr hi)
    flatEntry_normSq

/-- Quantified over ALL finite subdivision trees, not a bounded search test.
    Stronger leaf rules exploiting coupled constraints are indispensable. -/
theorem entry_only_root_never_accepts (c : Certificate Coordinate Entry) :
    check rejectEntry root c = false := by
  have hne : check rejectEntry root c ≠ true := by
    intro hc
    have hlocal : ∀ b e (_ : Unit), rejectEntry b e = true →
        b.Contains flatCoordinates → ¬ True := by
      intro b e _ hcheck hb _
      exact rejectEntry_ne_true_of_contains_flat b e hb hcheck
    exact check_sound (fun _ : Unit => flatCoordinates) (fun _ => True)
      rejectEntry hlocal c root hc () root_contains_flat True.intro
  cases h : check rejectEntry root c
  · rfl
  · exact False.elim (hne h)

noncomputable def flatMatrix : Matrix (Fin 6) (Fin 6) ℂ := fun _ _ => flatEntry

/-- The surviving relaxed point is NOT a unitary/MUB counterexample. -/
theorem flatMatrix_not_unitary : flatMatrix ∉ Matrix.unitaryGroup (Fin 6) ℂ := by
  intro hu
  have ho := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.orthonormalColumns_of_unitary flatMatrix hu
  have hs : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun _ : Fin 6 => flatEntry) (fun _ : Fin 6 => flatEntry) = 1 := by
    simpa [flatMatrix] using ho 0 0
  have hd : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun _ : Fin 6 => flatEntry) (fun _ : Fin 6 => flatEntry) = 0 := by
    simpa [flatMatrix] using ho 0 1
  have hbad : (1 : ℂ) = 0 := hs.symm.trans hd
  norm_num at hbad

end QuantumAlgorithm.MUBCover
