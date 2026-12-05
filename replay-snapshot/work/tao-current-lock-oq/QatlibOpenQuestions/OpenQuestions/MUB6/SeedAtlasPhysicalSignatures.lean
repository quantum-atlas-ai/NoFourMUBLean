module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasObservedSides
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroOrientation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceChartCoordinates

/-!
# The two source signatures of the physical matrix over the original first ellipsoid
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
open GramContinuation SideGram Neighborhood.Seed0 SignatureContinuation
open QatlibOpenQuestions.MUB6.SeedSide

theorem corner_eq_source (q : Phase) (i : Fin 4) :
    corner q i = SourceChartCoordinates.seedRead i q := by
  fin_cases i <;> rfl

/-- The source enclosure may give the four phases only through their exponentials.
The actual normalized upper-right and lower-left blocks keep their prescribed signs. -/
theorem physical_signatures (q : ParameterSpace → Phase) (cont : ContinuousOn q domain)
    (gramian : ∀ p∈domain, gram (q p) = (6 : ℂ) • (1 : CM))
    (seed : ∀ p∈domain, ∀ i, cis (physicalSeed (fun j => p j) i) =
      cis (SourceChartCoordinates.seedRead i (q p)))
    (center : 0 < (sourcePsi (upperRight (q 0))).im ∧ (sourcePsi (lowerLeft (q 0))).im < 0) :
    ∀ p∈domain, 2 < (sourcePsi (upperRight (q p))).im ∧ (sourcePsi (lowerLeft (q p))).im < -2 := by
  let h (p : ParameterSpace) := side (q p)
  let v (p : ParameterSpace) := side (q p)ᵀ
  have hc : ContinuousOn h domain := continuous_side.comp_continuousOn cont
  have tr : Continuous (fun a : Phase => aᵀ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_apply_apply j i
  have vc : ContinuousOn v domain := continuous_side.comp_continuousOn (tr.comp_continuousOn cont)
  have s (p) (hp : p∈domain) := both (q p) _ (gramian p hp)
    (fun i => (seed p hp i).trans (congrArg cis (corner_eq_source (q p) i).symm))
  rw [upperRight_eq,lowerLeft_eq,sourcePsi_horizontal,sourcePsi_vertical] at center
  intro p hp
  rw [upperRight_eq,lowerLeft_eq,sourcePsi_horizontal,sourcePsi_vertical]
  exact orientation_of_center_signs h v (fun x hx => (source_discriminants x hx).1)
    hc vc (fun x hx => (s x hx).1) (fun x hx => (s x hx).2) center.1 center.2 p hp

end QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
