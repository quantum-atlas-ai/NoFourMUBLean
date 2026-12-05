import MUB6Joint.Mixed.Group00Coverage
import MUB6Joint.Mixed.Group00Caps
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibDev.OpenQuestions.MUB6

/-- Radius of the Fourier chart selected by the indexed mixed atlas. -/
private theorem radius_at (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin 4) :
    (rows x c1 other (ids i)).r = ((Group00.records.get i).2.val.radius : ℝ) := by
  rw [rows_at_fourier]
  change ((chart i).entry.2.val.radius : ℝ) = _
  rw [entry_at]

/-- The four verified sphere covers supply the coverage field of the mixed atlas in their actual positions. -/
theorem greatest_with_cap_transfers (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (target : (i : Fin 4) → Fin (PilotCaps.published i).1 → SeedTargetE (Fin 2775) Empty (Fin 1))
    (transfer : ∀ i k (w : Fin 4 → ℝ),
      ((PilotCaps.published i).2 k).Hits ((Group00.records.get i).2.val.radius : ℝ) w →
      wnorm w = ((Group00.records.get i).2.val.radius : ℝ) →
      SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids i) (target i k) w)
    (rest : ∀ j, j ∉ Set.range ids → Nonempty (SeedBoundaryCoverE (rows x c1 other) Mixed.noRecords E j))
    (edge : ∀ e, Nonempty (EdgeBoundaryCover (rows x c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  classical
  apply greatest x c1 other E _ edge tao
  intro j
  by_cases hit : j ∈ Set.range ids
  · obtain ⟨i, rfl⟩ := hit
    have rad := radius_at x c1 other i
    refine ⟨{ β := Fin (PilotCaps.published i).1,
              box := fun k => {w | ((PilotCaps.published i).2 k).Hits ((Group00.records.get i).2.val.radius : ℝ) w},
              tgt := target i, hcover := ?_, htransfer := ?_ }⟩
    · intro w hw
      exact PilotCaps.covers i (hw.trans rad)
    · intro k w hw boundary
      exact transfer i k w hw (boundary.trans rad)
  · exact rest j hit

#print axioms greatest_with_cap_transfers
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_with_cap_transfers do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Pilot
