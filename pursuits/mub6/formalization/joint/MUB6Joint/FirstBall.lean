import MUB6Joint.FirstSeed
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRoundedCenter
import Lean.Util.CollectAxioms

/-! Assemble the original first seed record from its one remaining Stage C field. -/

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FirstBall
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.SeedAtlas Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)
open FirstActualEnclosure FirstRecordFrame MUB6Joint.FirstSeed

/-- The original Stage C center, with the release's block indexing. -/
noncomputable abbrev center : RMat6 := convertMatrix (NormalGram.lift StoredJacobian.Seed0.stored)

/-- The four tangent matrices in the original certificate coordinates. -/
noncomputable abbrev directions (a : Fin 4) : RMat6 := convertMatrix (storedDirections a)

/-- Published bounds for the physical columns and the full tangent matrix. -/
noncomputable abbrev columnBound : ℝ := (frame.t : ℝ) / frame.den
noncomputable abbrev fullBound : ℝ := (frame.lam : ℝ) / frame.den

/-- Stage C with the actual normalized first-seed center, frame and admissible radii. -/
noncomputable abbrev firstStage :=
  let r : ℝ := originalRadius
  let n : ℝ := WholeBall.Seed0.calibrated.budget
  StageCCert ((1 / (2 * Real.pi)) • center) directions (r / (2 * Real.pi)) (n / (2 * Real.pi))
    ((columnBound * r + n) / (2 * Real.pi)) ((fullBound * r + n) / (2 * Real.pi))

private theorem tangent_at (w : Fin 4 → ℝ) (i j : I6) :
    tang directions w i j = frame.tangent w (finSumFinEquiv i) (finSumFinEquiv j) := by
  rw [tangent_entry]
  simp [tang, directions, convertMatrix, Matrix.sum_apply]

private theorem column_le (w : Fin 4 → ℝ) (i : I6) :
    colnorm (tang directions w) i ≤ columnBound * wnorm w := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have h := (frame.bounds verified).2.2.1 w (e i)
  change Real.sqrt (∑ j, ((tang directions w) j i)^2) ≤ _
  simp only [tangent_at]
  let f := fun j : Fin 6 => (frame.tangent w j (e i))^2
  change Real.sqrt (∑ j, f (e j)) ≤ _
  rw [Equiv.sum_comp e]
  exact h

private theorem frob_le (w : Fin 4 → ℝ) :
    frob (tang directions w) ≤ fullBound * wnorm w := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have h := (frame.bounds verified).2.2.2 w
  rw [frob_eq_sqrt]
  simp only [sumsq, tangent_at]
  let f := fun (i j : Fin 6) => (frame.tangent w i j)^2
  change Real.sqrt (∑ i, ∑ j, f (e i) (e j)) ≤ _
  simp only [Equiv.sum_comp e]
  let row := fun i : Fin 6 => ∑ j, f i j
  change Real.sqrt (∑ i, row (e i)) ≤ _
  rw [Equiv.sum_comp e]
  change Real.sqrt (∑ i : Fin 6, ∑ j : Fin 6, (frame.tangent w i j)^2) ≤
    ((frame.lam : ℝ) / frame.den) * Real.sqrt (∑ k, (w k)^2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Every original field of seed zero is constructed once its specified Stage C certificate is supplied. -/
noncomputable def of_stage (C : firstStage) : SeedBallCert where
  theta0 := rationalPoint Center.Seed0.horizontalTheta
  Mth := NormalGram.lift originalFrame
  r := originalRadius
  o := 1
  P := center
  U := directions
  n := WholeBall.Seed0.calibrated.budget
  t := columnBound
  lamF := fullBound
  hMth := invertible
  ht0 := (frame.bounds verified).1
  hF0 := (frame.bounds verified).2.1
  hcol := column_le
  hfrob := frob_le
  hC1 := first_hC1
  stageC := C

/-- The actual binary64 phase center of the Stage C replay, in two blocks of three. -/
noncomputable abbrev gridCenter : RMat6 := convertMatrix (NormalGram.lift FirstRoundedCenter.stored)

/-- The Stage C input at the actual rounded center and all four recorded outer radii. -/
noncomputable abbrev releasedStage := StageCCert gridCenter directions gridH gridN gridCol gridF

private noncomputable def offset : RMat6 := (1 / (2 * Real.pi)) • center - gridCenter

private theorem offset_norm : frob offset ≤ (shiftBudget : ℝ) := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  let f := fun (i j : Fin 6) => ((1/(2*Real.pi)) * (StoredJacobian.Seed0.stored i j : ℝ) -
    (FirstRoundedCenter.stored i j : ℝ))^2
  rw [frob_eq_sqrt]
  change Real.sqrt (∑ i, ∑ j, f (e i) (e j)) ≤ _
  simp only [Equiv.sum_comp e]
  exact FirstRoundedCenter.shift_norm

private theorem recenter {δ : RMat6}
    (h : Admissible directions ((originalRadius : ℝ) / (2 * Real.pi))
      ((WholeBall.Seed0.calibrated.budget : ℝ) / (2 * Real.pi))
      ((columnBound * originalRadius + WholeBall.Seed0.calibrated.budget) / (2 * Real.pi))
      ((fullBound * originalRadius + WholeBall.Seed0.calibrated.budget) / (2 * Real.pi)) δ) :
    Admissible directions gridH gridN gridCol gridF (δ + offset) := by
  obtain ⟨⟨w, v, eq, hw, hv⟩, col, full⟩ := h
  obtain ⟨hr, hn, hc, hf⟩ := radii
  refine ⟨⟨w, v + offset, ?_, hw.trans hr, ?_⟩, ?_, ?_⟩
  · rw [eq, add_assoc]
  · exact (frob_add_le _ _).trans ((add_le_add hv offset_norm).trans hn)
  · intro j
    exact (colnorm_add_le _ _ j).trans
      ((add_le_add (col j) ((colnorm_le_frob offset j).trans offset_norm)).trans hc)
  · exact (frob_add_le _ _).trans ((add_le_add full offset_norm).trans hf)

/-- A continuous Stage C proof on the actually rounded inputs yields the original first ball. -/
noncomputable def from_released (C : releasedStage) : SeedBallCert := by
  have same (δ : RMat6) : gridCenter + (δ + offset) = (1 / (2 * Real.pi)) • center + δ := by
    unfold offset
    abel
  apply of_stage
  refine ⟨C.ι, C.α, C.u, C.a, C.v, C.s, C.O, C.U, C.hu0, C.htree, ?_, C.hsmall, ?_, ?_, C.hgraph⟩
  · intro l
    rcases C.hleaf l with rejected | keep
    · left
      intro δ h
      simpa only [LeafRej, same] using rejected (δ + offset) (recenter h)
    · exact Or.inr keep
  · intro a b miss δ h
    simpa only [EdgeOExcl, same] using C.hO a b miss (δ + offset) (recenter h)
  · intro a b miss δ h
    simpa only [EdgeUExcl, same] using C.hU a b miss (δ + offset) (recenter h)

/-- The published seed-ball exclusion theorem specialized to this certificate. -/
theorem excludes (C : firstStage) {K : Mat6} (hK : (of_stage C).Ball K) : ¬ QuartetEdge K :=
  (of_stage C).excludes hK

/-- Quartet exclusion on seed zero from its recorded Stage C input. -/
theorem excludes_released (C : releasedStage) {K : Mat6} (hK : (from_released C).Ball K) : ¬ QuartetEdge K :=
  (from_released C).excludes hK

#print axioms of_stage
#print axioms excludes_released
run_cmd do
  for name in #[``of_stage, ``excludes, ``excludes_released] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.FirstBall
