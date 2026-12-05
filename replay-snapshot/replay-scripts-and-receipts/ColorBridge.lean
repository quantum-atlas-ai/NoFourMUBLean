import KernelAtlas.X.SC175.ColorCertificate.Whole
import KernelAtlas.X.SC175.Rows2
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRankCover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
open Hadamard6 NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.StageCGraphColorCover

/-- Every index denotes the same two adjacency rows in the release and in the color certificate. -/
private theorem same_rows : ∀ v : Fin 408, oR2 v = orth v ∧ uR2 v = cross v := by
  decide +kernel

private theorem count_labels : labs2.length = 408 := by decide +kernel

private noncomputable def rank (v : Fin 408) : Fin 6 := ⟨rankValue v, (source_cover v.isLt).1⟩
private noncomputable def choices (v : Fin 408) (k : Fin 5) : Fin maskCount :=
  ⟨choiceIndex (5*v+k), (source_cover v.isLt).2.1 k k.isLt⟩
private noncomputable def neighbors (v : Fin 408) := cross v &&& domain (rankValue v)

/-- Each pair of proposed six-cliques would survive every removal rank on the released masks. -/
theorem no_two_colored {ι : Type*} [Fintype ι] [Nonempty ι] (six : 5 < Fintype.card ι) :
    ¬ ∃ A B : ι → Fin 408,
      (∀ i j, i ≠ j → (orth (A i)).testBit (A j) = true) ∧
      (∀ i j, i ≠ j → (orth (B i)).testBit (B j) = true) ∧
      ∀ i j, (cross (A i)).testBit (B j) = true := by
  apply QatlibOpenQuestions.MUB6.StageCRankCover.no_two rank
  · intro i j h
    exact (cross_symmetric i.isLt j.isLt).symm.trans h
  · intro a B inside clique
    have scope (j : ι) : (neighbors a).testBit (B j) = true := by
      obtain ⟨hr, hU⟩ := inside j
      change rankValue a ≤ rankValue (B j) at hr
      rw [neighbors, Nat.testBit_and, in_domain (source_cover a.isLt).1 (B j).isLt, hU]
      simp [hr]
    have masks (t : Fin maskCount) (v : Fin 408) (hit : (mask t).testBit v = true) :
        orth v &&& mask t = 0 := independent t.isLt v.isLt hit
    have covers (v : Fin 408) :
        (neighbors v ||| joinFive (fun k => mask (choices v k))) = joinFive (fun k => mask (choices v k)) :=
      (source_cover v.isLt).2.2
    exact no_clique_in_neighborhood (fun v : Fin 408 => orth v) neighbors
      (fun t : Fin maskCount => mask t) choices masks covers six a B scope clique

/-- The actual 408-label SC175 bit tables admit no pair of compatible six-cliques. -/
theorem noTwoReleased : NoTwoCliques (fun b d : Fin labs2.length => (oR2 b).testBit d = true)
    (fun b d : Fin labs2.length => (uR2 b).testBit d = true) := by
  rintro ⟨A, B, _, _, oa, ob, u⟩
  let castV (v : Fin labs2.length) : Fin 408 := ⟨v, count_labels ▸ v.isLt⟩
  apply no_two_colored (ι := I6) (by decide)
  refine ⟨fun i => castV (A i), fun i => castV (B i), ?_, ?_, ?_⟩
  · intro i j h
    rw [← (same_rows (castV (A i))).1]
    exact oa i j h
  · intro i j h
    rw [← (same_rows (castV (B i))).1]
    exact ob i j h
  · intro i j
    rw [← (same_rows (castV (A i))).2]
    exact u i j

#print axioms noTwoReleased
run_cmd do
  for d in #[``no_two_colored, ``noTwoReleased] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
