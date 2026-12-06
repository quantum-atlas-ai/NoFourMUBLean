import MUB6Joint.GenericSeedC1
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericSigns
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericEnclosureBridge
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.GenericSeedC1
open Matrix Metric Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation SourceChartCoordinates PhysicalNormalMap ProjectedPredictor MatchedChart
open SignatureContinuation ObservedSides SideGram
open MatchedPhaseError (flatten)
open GenericEnclosureBridge

/-- The common C1 consumer needs a single continuous physical phase family,
strictness of the seed throughout its actual ball, two signs at its center,
and the released phase error. No pointwise signed-root oracle is required. -/
theorem hC1_of_physical_family (t : Fin 4 → ℝ) (m : SeedMatrix)
    (P : Phase) (U : Directions4) (r n : ℝ) (hr : 0 ≤ r) (q : Parameters → Phase)
    (cont : ContinuousOn q (closedBall 0 r))
    (strict : ∀ p ∈ closedBall 0 r, 0 < Affine.strictR (SpecifiedSides.params (SourceEnclosure.sourceAngles t m p)))
    (gramian : ∀ p ∈ closedBall 0 r, gram (q p) = (6:ℂ) • (1:CM))
    (seed : ∀ p ∈ closedBall 0 r, ∀ i, cis (SourceEnclosure.sourceAngles t m p i) = cis (seedRead i (q p)))
    (center : 0 < (sourcePsi (upperRight (q 0))).im ∧ (sourcePsi (lowerLeft (q 0))).im < 0)
    (err : ∀ p ∈ closedBall 0 r, ‖flatten (q p) - flatten P -
      flatten (MatchedPhaseError.tangent U p)‖ ≤ n)
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ r) :
    0 < seedR (seedOf (t + m *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO 1 (seedOf (t + m *ᵥ w)) (phaseMat Q) ∧
        frob (Q - convertMatrix P - tang (fun k => convertMatrix (U k)) w - wind N) ≤ n := by
  apply hC1_of_signed_phase t m P U r n _ w hw
  intro v hv
  let p := sourcePoint v
  have hp : p ∈ closedBall 0 r := sourcePoint_mem_closedBall v hv
  have angles : SourceEnclosure.sourceAngles t m p = t + m *ᵥ v :=
    funext (sourceAngles_sourcePoint t m v)
  have sign := GenericSigns.physical_signatures r hr (SourceEnclosure.sourceAngles t m)
    strict q cont gramian seed center p hp
  have rep := GenericSigns.physical_representative (q p) (SourceEnclosure.sourceAngles t m p)
    (gramian p hp) (seed p hp) sign
  rw [angles] at rep
  refine ⟨?_, q p, rep, chart_error_norm (q p) P U v n (err p hp)⟩
  simpa only [angles] using strict p hp

/-- The exact output shape of the generic source enclosure is sufficient.
The center sign is anchored at the actual physical phase, while strictness
remains the independent whole-seed condition. -/
theorem hC1_of_normal_chart (t : Fin 4 → ℝ) (m : SeedMatrix)
    (P : Phase) (U : Directions4) (r n : ℝ) (hr : 0 ≤ r)
    (q : Phase) (u : Directions4) (h : Hessian4)
    (strict : ∀ p ∈ closedBall 0 r, 0 < Affine.strictR (SpecifiedSides.params (SourceEnclosure.sourceAngles t m p)))
    (center : 0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0)
    (graph : ∃ f : Parameters → Normal,
      chart q u h 0 (f 0) = q ∧ ContinuousOn f (closedBall 0 r) ∧
      ∀ p ∈ closedBall 0 r,
        let phase := chart q u h p (f p)
        gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (SourceEnclosure.sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase - flatten P - flatten (MatchedPhaseError.tangent U p)‖ < n)
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ r) :
    0 < seedR (seedOf (t + m *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO 1 (seedOf (t + m *ᵥ w)) (phaseMat Q) ∧
        frob (Q - convertMatrix P - tang (fun k => convertMatrix (U k)) w - wind N) ≤ n := by
  obtain ⟨f, at0, cont, spec⟩ := graph
  let family (p : Parameters) := chart q u h p (f p)
  apply hC1_of_physical_family t m P U r n hr family (chart_continuousOn_closedBall q u h f r cont)
    strict (fun p hp => (spec p hp).1) (fun p hp => (spec p hp).2.1) _ (fun p hp => (spec p hp).2.2.le) w hw
  change 0 < (sourcePsi (upperRight (chart q u h 0 (f 0)))).im ∧
    (sourcePsi (lowerLeft (chart q u h 0 (f 0)))).im < 0
  rw [at0]
  exact center

#print axioms hC1_of_normal_chart
run_cmd do
  for decl in [``hC1_of_physical_family,``hC1_of_normal_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.GenericSeedC1
