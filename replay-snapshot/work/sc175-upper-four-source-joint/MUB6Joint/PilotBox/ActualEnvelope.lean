import MUB6Joint.PilotBox.Envelope
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Envelope
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open SideGram GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open SourceEnclosure (BoundedEnclosure sourceAngles)
open MatchedPhaseError (flatten)
open NormalBasis (horizontal)
open PublishedProjection (RowConvention)
open PublishedFlat.Physical (whole)
open CenterPhaseLift (sqMass)

/-- Apply the closed-ball continuation to the same physical germ and phase lift used
by the exact product coefficients of the uniform estimates. -/
theorem continue_actual (s : Witness) (limits : WholeBall.Bounds) (conv : RowConvention)
    (accepted : BoundedEnclosure limits conv)
    (t : Fin 4 → ℝ) (m : SeedMatrix) (h v : Parameters → Space) (q : Phase)
    (base : whole t (h 0) (v 0) = phaseMatrix6 q)
    (gap : Real.sqrt (sqMass (horizontal q-NormalGram.lift s.phases)) ≤ (limits.gapP:ℝ))
    (regular : ContinuousAt (fun p => whole (sourceAngles t m p) (h p) (v p)) 0)
    (near : ∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical (whole (sourceAngles t m p) (h p) (v p)))
    (w : Weights) (a : TangentNormal) (b : QuadraticNormal)
    (est : Estimates limits conv w q m a b (directions s)) :
    Corrected limits q t m a b (NormalGram.lift s.phases) (directions s) := by
  have at0 : sourceAngles t m 0 = t := by
    funext j
    simp [sourceAngles]
  have base' : whole (sourceAngles t m 0) (h 0) (v 0) = phaseMatrix6 q := by
    rw [at0]
    exact base
  have center : ‖flatten (horizontal q) - flatten (NormalGram.lift s.phases)‖ ≤ (limits.gapP:ℝ) := by
    rw [← map_sub, ObservedSides.flatten_norm]
    exact gap
  apply accepted w q t m a b (fun p => B (h p)) (fun p => C (v p))
    (fun p => ForcedCompletion.forced (B (h p)) (C (v p)) (E (sourceAngles t m p)))
    (NormalGram.lift s.phases) (directions s) est.jac est.res regular base' _ est.h2 center est.first
  filter_upwards [near] with p hp
  exact ⟨hp.1, hp.2.1⟩

#print axioms continue_actual
run_cmd do
  for ax in ← Lean.collectAxioms ``continue_actual do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Envelope
