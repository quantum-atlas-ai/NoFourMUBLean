import KernelAtlas.Seed1Check.ColorCertificate.Whole
import KernelAtlas.Seed1Check.ColorCertificate.Pigeon
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate

private theorem hasColor (v j : Fin 783) (higher : rankValue v ≤ rankValue j)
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

private theorem local_exclusion (v : Fin 783) (B : Fin 6 → Fin 783)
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

/-- The published seed 1 graph excludes two compatible orthogonal six-cliques. -/
theorem no_two_six : ¬ ∃ A B : Fin 6 → Fin 783,
    (∀ i j, i ≠ j → (orth (A i)).testBit (A j) = true) ∧
    (∀ i j, i ≠ j → (orth (B i)).testBit (B j) = true) ∧
    ∀ i j, (cross (A i)).testBit (B j) = true := by
  rintro ⟨A, B, orthA, orthB, ab⟩
  have raise (k : Nat) (a b : Fin 6 → Fin 783) (ha : ∀ i, k ≤ rankValue (a i))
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
  exact (Nat.not_le_of_gt (source_cover (A 0).isLt).1) ((levels 2).1 0)

#print axioms no_two_six
run_cmd do
  for ax in ← Lean.collectAxioms ``no_two_six do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
