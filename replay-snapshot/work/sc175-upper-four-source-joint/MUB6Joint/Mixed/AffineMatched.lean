import MUB6Joint.Mixed.MatchedRepresentative
import MUB6Joint.Mixed.SourceRow
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Transfer an exclusion on the released affine envelope to its original
matched Hadamard chart. -/
theorem SourceRow.excludes_with_affine (a : SourceRow)
    (affine :
      let s := a.entry.2.val
      ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius : ℝ) →
        frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
        ¬ QuartetEdge (phaseMat Q))
    (c1 : a.Matched) {K : Mat6} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ)
    (within : wnorm w ≤ (a.entry.2.val.radius : ℝ))
    (matched : MatchedO a.orient
      (seedOf ((fun j => (a.theta j : ℝ)) + ((Rat.castHom ℝ).mapMatrix a.frame).mulVec w)) K) :
    ¬ QuartetEdge K := by
  obtain ⟨strict, Q, N, rep, near⟩ := c1 w within
  exact excludes_of_rep strict had rep matched (affine Q N w within near)

#print axioms SourceRow.excludes_with_affine
run_cmd do
  for ax in ← Lean.collectAxioms ``SourceRow.excludes_with_affine do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier
