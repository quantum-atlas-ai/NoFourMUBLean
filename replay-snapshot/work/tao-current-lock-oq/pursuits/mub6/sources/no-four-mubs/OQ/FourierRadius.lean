import NoFourMUBs.X.Main
import NoFourMUBs.SeedAtlas.XShape
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAtlasRadius
import Lean.Util.CollectAxioms

/-! Adapt SC175's statement to the radius and the phase order of the published F6-012 edge. -/
set_option autoImplicit false
set_option warningAsError true
open Matrix Hadamard6
open QatlibOpenQuestions.MUB6
namespace NoFourMUBs.OQ
open SeedAtlas

noncomputable abbrev publishedEdgeRadius := FourierAtlasRadius.radius

theorem checker_phase_eq_edge_phase : X.PF = F6phase := FourierAtlasRadius.phase_eq

theorem published_X_of_phase_certificate
    (exclude : ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ),
      frob (hor (Q - X.PF + wind N)) ≤ 7/40 →
      IsHadamard (phaseMat Q) → ¬ QuartetEdge (phaseMat Q)) :
    XExclusion publishedEdgeRadius := by
  intro δ horizontal small
  apply FourierAtlasRadius.at_edge frob hor (fun Q => IsHadamard (phaseMat Q) → ¬ QuartetEdge (phaseMat Q))
    _ δ (X.hor_eq_self horizontal) small
  intro Q bound
  apply exclude Q 0
  have wz : wind (0 : Matrix I6 I6 ℤ) = 0 := FourierAtlasRadius.zero_winding
  rw [wz,add_zero]
  exact bound

#print axioms published_X_of_phase_certificate
run_cmd do
  for a in ← Lean.collectAxioms ``published_X_of_phase_certificate do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"
end NoFourMUBs.OQ
