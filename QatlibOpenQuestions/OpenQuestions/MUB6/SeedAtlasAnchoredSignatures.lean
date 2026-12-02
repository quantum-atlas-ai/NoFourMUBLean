module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalSignatures
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks

/-!
# Anchoring the physical signatures to the actual two certified center roots
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
open QatlibOpenQuestions.MUB6.SeedSide
open GramContinuation SideGram Neighborhood.Seed0 SignatureContinuation
open ForcedCompletion.Seed0 (joinBlocks splitIndices)
open Orientation

theorem gauge_horizontal (q : Phase) : gauge (NormalBasis.horizontal q) = gauge q := by
  ext i j
  simp only [gauge,NormalBasis.horizontal]
  ring

theorem joined_center_blocks (t : Fin 4 → ℝ) (h v : Space) (d : M3) (q : Phase)
    (base : joinBlocks (E t) (B h) (C v) d = phaseMatrix6 q) :
    upperRight (NormalBasis.horizontal q) = B h ∧ lowerLeft (NormalBasis.horizontal q) = C v := by
  let H := joinBlocks (E t) (B h) (C v) d
  have hr (i : Fin 6) : H 0 i = 1 := by
    fin_cases i <;> first | rfl | change cis 0 = 1; simp [cis]
  have hc (i : Fin 6) : H i 0 = 1 := by
    fin_cases i <;> first | rfl | change cis 0 = 1; simp [cis]
  have g := gauge_of_axes q (fun i => by rw [←base]; exact hr i) (fun i => by rw [←base]; exact hc i)
  rw [upperRight,lowerLeft,gauge_horizontal,g,←base]
  constructor <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;> rfl

/-- The physical chart center is the horizontal phase of the known source completion.
This removes all orientation hypotheses on the continued chart. -/
theorem from_matched_center (q : ParameterSpace → Phase) (cont : ContinuousOn q domain)
    (gramian : ∀ p∈domain, gram (q p) = (6 : ℂ) • (1 : CM))
    (seed : ∀ p∈domain, ∀ i, cis (physicalSeed (fun j => p j) i) =
      cis (SourceChartCoordinates.seedRead i (q p)))
    (h v : Space) (hh : h ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε)
    (t : Fin 4 → ℝ) (d : M3) (basePhase : Phase)
    (base : joinBlocks (E t) (B h) (C v) d = phaseMatrix6 basePhase)
    (anchor : q 0 = NormalBasis.horizontal basePhase) :
    ∀ p∈domain, 2 < (sourcePsi (upperRight (q p))).im ∧ (sourcePsi (lowerLeft (q p))).im < -2 := by
  apply physical_signatures q cont gramian seed
  obtain ⟨e,f⟩ := joined_center_blocks t h v d basePhase base
  rw [anchor,e,f,sourcePsi_horizontal,sourcePsi_vertical]
  exact ⟨(Orientation.Seed0.horizontal_orientation h hh).2,(Orientation.Seed0.vertical_orientation v hv).2⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
