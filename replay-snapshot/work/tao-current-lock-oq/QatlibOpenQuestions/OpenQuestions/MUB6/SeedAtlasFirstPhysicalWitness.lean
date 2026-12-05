module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalEnvelope
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFullStrictSeed

/-!
# A physical representative in the published first-seed phase tube
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix GramContinuation MatchedChart PhysicalNormalMap SourceChartCoordinates
open Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0
open SignatureContinuation ObservedSides SideGram ForcedCompletion.Seed0
open FirstActualEnclosure
open NormalGram (lift)
open StoredJacobian.Seed0 (stored)

/-- Physical dephased Hadamard representative, prescribed corner and side signs,
and the unit row and column phases recovering the original matrix. -/
def represents (w : Fin 4 → ℝ) (q : Phase) : Prop :=
  (∀ i j, Complex.normSq (phaseMatrix6 (gauge q) i j) = 1) ∧
  gram (gauge q) = (6 : ℂ) • (1 : CM) ∧
  (∀ i, phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1) ∧
  (phaseMatrix6 (gauge q)).submatrix front front = E (physicalSeed w) ∧
  (0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0) ∧
  ∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i) = 1) ∧
    (∀ j, Complex.normSq (c j) = 1) ∧
    ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j

/-- Every parameter in the *released* closed seed-zero ellipsoid has a signed physical
representative whose unwrapped phase is within the released Frobenius error budget
of the published center plus its stored tangent. Zero winding suffices. -/
theorem first_seed_witness (w : Fin 4 → ℝ)
    (hw : Real.sqrt (∑ j, w j^2) ≤ (originalRadius : ℝ)) :
    19 < strictR (sourcePhase w) ∧ ∃ q : Phase, represents w q ∧
      Real.sqrt (∑ i, ∑ j, (q i j - lift stored i j -
        MatchedPhaseError.tangent storedDirections (sourcePoint w) i j)^2) <
        (WholeBall.Seed0.calibrated.budget : ℝ) := by
  obtain ⟨h,v,_,_,q,f,_,_,_,_,spec⟩ := released_signed_chart
  let p := sourcePoint w
  let phase := chart (NormalBasis.horizontal q) (linearPart h v) (quadraticPart h v) p (f p)
  obtain ⟨_,orth,seed,err,signs⟩ := spec p (source_domain w hw)
  refine ⟨full_source_ellipsoid w hw, phase, physical_representative phase (physicalSeed w) orth seed signs, ?_⟩
  rw [← map_sub, ← map_sub, flatten_norm] at err
  exact err

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
