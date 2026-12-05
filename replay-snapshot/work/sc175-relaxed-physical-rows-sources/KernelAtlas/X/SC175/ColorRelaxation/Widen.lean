import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains000
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains016
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains032
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains048
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains064
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains080
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains096
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains112
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains128
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains144
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains160
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains176
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains192
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains208
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains224
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains240
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains256
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains272
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains288
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains304
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains320
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains336
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains352
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains368
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains384
import KernelAtlas.X.SC175.ColorRelaxation.Contains.Contains400
import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas


private theorem allIncluded : allNat 408 containsRow = true := by
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Contains000.checked
  · exact Contains016.checked
  · exact Contains032.checked
  · exact Contains048.checked
  · exact Contains064.checked
  · exact Contains080.checked
  · exact Contains096.checked
  · exact Contains112.checked
  · exact Contains128.checked
  · exact Contains144.checked
  · exact Contains160.checked
  · exact Contains176.checked
  · exact Contains192.checked
  · exact Contains208.checked
  · exact Contains224.checked
  · exact Contains240.checked
  · exact Contains256.checked
  · exact Contains272.checked
  · exact Contains288.checked
  · exact Contains304.checked
  · exact Contains320.checked
  · exact Contains336.checked
  · exact Contains352.checked
  · exact Contains368.checked
  · exact Contains384.checked
  · exact Contains400.checked

private theorem include_bits {a b : Nat} (h : a ||| b = b) (i : Nat)
    (ha : a.testBit i = true) : b.testBit i = true := by
  have bits := congrArg (fun n : Nat => n.testBit i) h
  simpa only [Nat.testBit_or, ha, Bool.true_or] using bits.symm

private theorem original_bits (i j : Nat) (hi : i < 408) :
    ((oR2 i).testBit j = true → (orth i).testBit j = true) ∧
    ((uR2 i).testBit j = true → (cross i).testBit j = true) := by
  have h := allNat_spec allIncluded i hi
  simp only [containsRow, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨include_bits h.1 j, include_bits h.2 j⟩

private theorem decision_widen (i j o u : Nat) (hi : i < 408) (hj : j < 408)
    (h : UpperPairs.decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 i j o u = true) :
    UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross i j o u = true := by
  have ij := original_bits i j hi
  have ji := original_bits j i hj
  simp only [UpperPairs.decision, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  constructor
  · rcases h.1 with (keep | direct) | joint
    · exact Or.inl (Or.inl ⟨ij.1 keep.1, ji.1 keep.2⟩)
    · exact Or.inl (Or.inr direct)
    · exact Or.inr joint
  · rcases h.2 with (keep | direct) | joint
    · exact Or.inl (Or.inl ⟨ij.2 keep.1, ji.2 keep.2⟩)
    · exact Or.inl (Or.inr direct)
    · exact Or.inr joint

private theorem implication_all {n : Nat} {f g : Nat → Bool}
    (hf : allNat n f = true)
    (mono : ∀ k < n, f k = true → g k = true) : allNat n g = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true at hf
    change (g n && allNat n g) = true
    have h := Bool.and_eq_true_iff.mp hf
    exact Bool.and_eq_true_iff.mpr ⟨mono n (by omega) h.1,
      ih h.2 (fun k hk => mono k (by omega))⟩

/-- A checked row for the original graph provides the same physical witnesses for the relaxed graph. -/
theorem widen_row {i : Nat} (hi : i < 408) (original : UpperPairs.Row i) : Row i := by
  refine ⟨original.orth, original.unbiased, ?_⟩
  apply implication_all original.valid
  intro j hj physical
  exact decision_widen i (i + j) (original.orth (i + j)) (original.unbiased (i + j))
    hi (by omega) physical

/-- Reuse an interval of originally checked rows within the released label range. -/
theorem widen_rows {lo hi : Nat} (inside : hi ≤ 408) (rows : UpperPairs.Rows lo hi) :
    Rows lo hi := by
  intro i hlo hhi
  obtain ⟨source⟩ := rows i hlo hhi
  exact ⟨widen_row (by omega) source⟩

#print axioms widen_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``widen_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
