import KernelAtlas.X.SC175.ColorCertificate.Whole
import KernelAtlas.X.SC175.ColorCertificate.SourceRows
import KernelAtlas.X.SC175.ColorCertificate.Pigeon
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate

private theorem hasColor (v j : Fin 408) (higher : rankValue v ≤ rankValue j)
    (edge : (cross v).testBit j = true) : ∃ k : Fin 5, (color v k).testBit j = true := by
  have cover := congrArg (fun z : Nat => z.testBit j) (source_cover v.isLt).2.2
  have dom := in_domain (source_cover v.isLt).1 j.isLt
  have hit : (covered v).testBit j = true := by
    simpa [Nat.testBit_or, Nat.testBit_and, edge, dom, higher] using cover.symm
  simp only [covered, Nat.testBit_or, Bool.or_eq_true] at hit
  rcases hit with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

private theorem local_exclusion (v : Fin 408) (B : Fin 6 → Fin 408)
    (higher : ∀ i, rankValue v ≤ rankValue (B i)) (edges : ∀ i, (cross v).testBit (B i) = true)
    (clique : ∀ i j, i ≠ j → (orth (B i)).testBit (B j) = true) : False := by
  let f (i : Fin 6) := Classical.choose (hasColor v (B i) (higher i) (edges i))
  have hf (i : Fin 6) : (color v (f i)).testBit (B i) = true :=
    Classical.choose_spec (hasColor v (B i) (higher i) (edges i))
  obtain ⟨i,j,ne,same⟩ := repeatSix f
  have bound := (source_cover v.isLt).2.1 (f i) (f i).isLt
  have disjoint := independent bound (B i).isLt (hf i)
  have other := hf j
  rw [← same] at other
  change (mask (choiceIndex (5*v+f i))).testBit (B j) = true at other
  have bits := congrArg (fun z : Nat => z.testBit (B j)) disjoint
  simp [Nat.testBit_and, clique i j ne, other] at bits

/-- The actual 408 released bit rows exclude any two compatible cliques of size six. -/
theorem no_two_six : ¬ ∃ A B : Fin 6 → Fin 408,
    (∀ i j, i ≠ j → (oR2 (A i)).testBit (A j) = true) ∧
    (∀ i j, i ≠ j → (oR2 (B i)).testBit (B j) = true) ∧
    ∀ i j, (uR2 (A i)).testBit (B j) = true := by
  rintro ⟨A, B, oa, ob, crossAB⟩
  have orthA (i j : Fin 6) (h : i ≠ j) : (orth (A i)).testBit (A j) = true := by
    rw [← (source_rows (A i) (A i).isLt).1]; exact oa i j h
  have orthB (i j : Fin 6) (h : i ≠ j) : (orth (B i)).testBit (B j) = true := by
    rw [← (source_rows (B i) (B i).isLt).1]; exact ob i j h
  have ab (i j : Fin 6) : (cross (A i)).testBit (B j) = true := by
    rw [← (source_rows (A i) (A i).isLt).2]; exact crossAB i j
  have raise (k : Nat) (a b : Fin 6 → Fin 408) (ha : ∀ i, k ≤ rankValue (a i))
      (hb : ∀ j, k ≤ rankValue (b j)) (ho : ∀ i j, i ≠ j → (orth (b i)).testBit (b j) = true)
      (hu : ∀ i j, (cross (a i)).testBit (b j) = true) (i : Fin 6) : k+1 ≤ rankValue (a i) := by
    by_cases eqn : rankValue (a i) = k
    · apply False.elim
      apply local_exclusion (a i) b _ (hu i) ho
      simpa only [eqn] using hb
    · have lo := ha i
      omega
  have levels (k : Nat) : (∀ i, k ≤ rankValue (A i)) ∧ ∀ j, k ≤ rankValue (B j) := by
    induction k with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
    | succ k ih =>
      exact ⟨raise k A B ih.1 ih.2 orthB ab,
        raise k B A ih.2 ih.1 orthA (fun j i => (cross_symmetric (B j).isLt (A i).isLt).trans (ab i j))⟩
  exact (Nat.not_le_of_gt (source_cover (A 0).isLt).1) ((levels 6).1 0)

#print axioms no_two_six
run_cmd do
  for ax in ← Lean.collectAxioms ``no_two_six do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
