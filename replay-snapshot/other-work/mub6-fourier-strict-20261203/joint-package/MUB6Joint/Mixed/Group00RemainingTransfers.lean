import MUB6Joint.Mixed.Group00CapTransfers
import MUB6Joint.Mixed.Group00Reciprocal
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibDev.OpenQuestions.MUB6
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- Existence of one target for every point on a specified original pilot cap. -/
def CapTransfer (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (i : Fin 4) (k : Fin (PilotCaps.published i).1) : Prop :=
  ∃ tgt : SeedTargetE (Fin 2775) Empty (Fin 1), ∀ w : Fin 4 → ℝ,
    ((PilotCaps.published i).2 k).Hits ((Group00.records.get i).2.val.radius : ℝ) w →
    wnorm w = ((Group00.records.get i).2.val.radius : ℝ) →
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids i) tgt w

/-- The reciprocal transfers between seeds 2346 and 2598 remove two obligations from the four original boundary covers. -/
theorem greatest_from_other_caps (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (caps : ∀ (i : Fin 4) (k : Fin (PilotCaps.published i).1), (i.val, k.val) ≠ (0,11) → (i.val,k.val) ≠ (2,4) → CapTransfer x c1 other E i k)
    (rest : ∀ j, j ∉ Set.range ids → Nonempty (SeedBoundaryCoverE (rows x c1 other) Mixed.noRecords E j))
    (edge : ∀ e, Nonempty (EdgeBoundaryCover (rows x c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  classical
  have rad (i : Fin 4) : (rows x c1 other (ids i)).r = ((Group00.records.get i).2.val.radius : ℝ) := by
    rw [rows_at_fourier]
    change ((chart i).entry.2.val.radius : ℝ) = _
    rw [entry_at]
  have each (i : Fin 4) (k : Fin (PilotCaps.published i).1) : CapTransfer x c1 other E i k := by
    by_cases a : (i.val,k.val) = (0,11)
    · have hi : i = 0 := Fin.ext (congrArg Prod.fst a)
      subst i
      have hk : k = 11 := Fin.ext (congrArg Prod.snd a)
      subst k
      refine ⟨.seed (.t0 (ids 2) Shard2346to2347.row2346cap11.winding), ?_⟩
      intro w hit hw
      exact cap2346to2598 x c1 other E (hw.trans (rad 0).symm) (by rw [rad]; exact hit)
    by_cases b : (i.val,k.val) = (2,4)
    · have hi : i = 2 := Fin.ext (congrArg Prod.fst b)
      subst i
      have hk : k = 4 := Fin.ext (congrArg Prod.snd b)
      subst k
      refine ⟨.seed (.t0 (ids 0) Shard2598to2599.row2598cap4.winding), ?_⟩
      intro w hit hw
      exact cap2598to2346 x c1 other E (hw.trans (rad 2).symm) (by rw [rad]; exact hit)
    exact caps i k a b
  unfold CapTransfer at each
  choose target transfers using each
  exact greatest_with_cap_transfers x c1 other E target transfers rest edge tao

#print axioms greatest_from_other_caps
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_from_other_caps do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Pilot
