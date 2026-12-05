import MUB6Joint.FirstBall
import MUB6Joint.HintTangentData
import Lean.Util.CollectAxioms

/-! Bind the hinted integer checker's center, frame and four outer radii to the original first SeedBallCert. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.HintBinding
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check
open QatlibOpenQuestions.MUB6.SeedAtlas
open FirstRecordFrame Neighborhood.Seed0

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

/-- All 36 published radian entries agree exactly before taking the complex exponential. -/
theorem center_eq : Pmat tab.pq = FirstBall.center := by
  have rat : ∀ j i : I6, tab.pq j i = StoredJacobian.Seed0.stored (ix j) (ix i) := by decide +kernel
  ext j i
  change (tab.pq j i:ℝ) = (StoredJacobian.Seed0.stored (ix j) (ix i):ℝ)
  exact congrArg (fun x : ℚ => (x:ℝ)) (rat j i)

/-- Every coefficient of each of the four directions is exactly the published dyadic. -/
theorem frame_eq : Tmat tcfg2 tq2 = FirstBall.directions := by
  have rat : ∀ (k : Fin 4) (j i : I6),
      (((tcfg2.Tp k j i : ℤ) - tcfg2.OT : ℤ) : ℚ) / tq2.DT = FirstTangent.storedU (ix j,ix i) k := by
    decide +kernel
  funext k j i
  change ((((tcfg2.Tp k j i : ℤ) - tcfg2.OT : ℤ) : ℝ) / tq2.DT) = (FirstTangent.storedU (ix j,ix i) k:ℝ)
  exact_mod_cast rat k j i

private theorem monotone {T : Fin 4 → RMat6} {h n r f H N R F : ℝ} {δ : RMat6}
    (hh : h ≤ H) (hn : n ≤ N) (hr : r ≤ R) (hf : f ≤ F) (ad : Admissible T h n r f δ) :
    Admissible T H N R F δ := by
  obtain ⟨⟨w,v,eq,hw,hv⟩,hc,ha⟩ := ad
  exact ⟨⟨w,v,eq,hw.trans hh,hv.trans hn⟩,fun i => (hc i).trans hr,ha.trans hf⟩

/-- The numbers in the integer checker dominate all four original cycle radii. -/
theorem outer :
    let r : ℝ := originalRadius
    let n : ℝ := WholeBall.Seed0.calibrated.budget
    r/(2*Real.pi) ≤ tq2.rHbar ∧ n/(2*Real.pi) ≤ tq2.nbar ∧
    (FirstBall.columnBound*r+n)/(2*Real.pi) ≤ pq.rbar ∧
    (FirstBall.fullBound*r+n)/(2*Real.pi) ≤ pq.rFbar := by
  have raw : gridH ≤ tq2.rHbar ∧ gridN ≤ tq2.nbar ∧ gridCol ≤ pq.rbar ∧ gridF ≤ pq.rFbar := by decide +kernel
  have eps : (0:ℝ) ≤ (shiftBudget:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  obtain ⟨hh,hn,hc,hf⟩ := radii
  refine ⟨hh.trans (Rat.cast_le.mpr raw.1), ?_, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right eps).trans hn).trans (Rat.cast_le.mpr raw.2.1)
  · exact ((le_add_of_nonneg_right eps).trans hc).trans (Rat.cast_le.mpr raw.2.2.1)
  · exact ((le_add_of_nonneg_right eps).trans hf).trans (Rat.cast_le.mpr raw.2.2.2)

/-- The source Stage C object at the exact checker input with all four concrete outer bounds. -/
noncomputable abbrev CheckedStage := StageCCert ((1/(2*Real.pi)) • Pmat tab.pq)
  (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar

/-- Once the 144-slab cover and the graph edges are assembled, this creates the original first seed ball. -/
noncomputable def ball (C : CheckedStage) : NoFourMUBs.SeedAtlas.SeedBallCert := by
  have C' : StageCCert ((1/(2*Real.pi)) • FirstBall.center)
      FirstBall.directions tq2.rHbar tq2.nbar pq.rbar pq.rFbar := by
    rw [← center_eq, ← frame_eq]
    exact C
  obtain ⟨hh,hn,hc,hf⟩ := outer
  apply FirstBall.of_stage
  refine ⟨C'.ι,C'.α,C'.u,C'.a,C'.v,C'.s,C'.O,C'.U,C'.hu0,C'.htree,?_,C'.hsmall,?_,?_,C'.hgraph⟩
  · intro l
    rcases C'.hleaf l with neg|pos
    · exact Or.inl (fun δ ad => neg δ (monotone hh hn hc hf ad))
    · exact Or.inr pos
  · exact fun a b h δ ad => C'.hO a b h δ (monotone hh hn hc hf ad)
  · exact fun a b h δ ad => C'.hU a b h δ (monotone hh hn hc hf ad)

#print axioms ball
run_cmd do
  for ax in ← Lean.collectAxioms ``ball do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.HintBinding
