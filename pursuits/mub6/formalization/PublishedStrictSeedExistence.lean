import NoFourMUBs.L1.Existence
import NoFourMUBs.SeedAtlas.Seed
import Lean.Util.CollectAxioms

/-!
# Positive-orientation Hadamard completions on strict seeds
Consume the unmodified NoFourMUBS 4.33 declarations in their native package.
-/

set_option autoImplicit false
set_option warningAsError true
open Hadamard6 NoFourMUBs.Side NoFourMUBs.Step2

namespace NoFourMUBs.SeedAtlas

/-- The published +1 orientation arises by conjugating the canonical minus-oriented
completion of the conjugate strict seed. -/
theorem positiveMatched_exists_of_strict (p : Seed) (hp : 0 < seedR p) :
    ∃ H : Had6, MatchedO 1 p H.1 := by
  have hp' : 0 < seedR (L1.conjSeed p) := by rwa [L1.seedR_conj]
  obtain ⟨K,hK⟩ := L1.matchedExistence ⟨L1.conjSeed p,hp'⟩
  refine ⟨⟨conjM K.1, isHadamard_conjM K.2⟩,?_⟩
  have h := conj_matchedO ((matchedO_neg_iff hp' K).2 hK)
  simpa only [neg_neg,conjSeed_conjSeed] using h

/-- At every parameter with a strict seed there is an exact matched Hadamard
completion. Locating that completion in a prescribed phase-lift box is separate. -/
theorem positiveMatched_on_parameter_ball (theta : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (r : ℝ)
    (hs : ∀ w, wnorm w ≤ r → 0 < seedR (seedOf (theta w))) :
    ∀ w, wnorm w ≤ r → ∃ H : Had6, MatchedO 1 (seedOf (theta w)) H.1 :=
  fun w hw => positiveMatched_exists_of_strict _ (hs w hw)

run_cmd
  for n in #[``positiveMatched_exists_of_strict, ``positiveMatched_on_parameter_ball] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in native strict-seed result {n}"
#print axioms positiveMatched_on_parameter_ball

end NoFourMUBs.SeedAtlas
