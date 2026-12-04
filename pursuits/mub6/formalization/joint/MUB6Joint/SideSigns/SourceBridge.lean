import MUB6Joint.SideSigns.MatchedCharts
import MUB6Joint.FirstSeed
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Pilot
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.MixedFourier.Pilot
open MUB6Joint.FirstSeed (convertMatrix)
open SourceChartCoordinates (seedRead)
open MatchedPhaseError (flatten)
open GramContinuation (Phase gram phaseMatrix6)
open ObservedSides (sourcePoint)

private theorem physical_hadamard (q : Phase) (g : gram q = (6:ℂ) • 1) :
    Hadamard6.IsHadamard (phaseMat (convertMatrix q)) := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  constructor
  · intro i j
    simp [phaseMat, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  · change (phaseMatrix6 q).submatrix e e * ((phaseMatrix6 q).submatrix e e)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    change (gram q).submatrix e e = _
    rw [g]
    change (6:ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

private theorem physical_corner (q : Phase) (θ : Fin 4 → ℝ)
    (angles : ∀ j, SideGram.cis (θ j) = SideGram.cis (seedRead j q)) :
    leadingBlock (dephase (phaseMat (convertMatrix q))) = seedCorner (seedOf θ) := by
  let e : Equiv.Perm I6 := 1
  have eq := leadingBlock_cornerMat_phaseMat 0 e e (convertMatrix q)
  change leadingBlock (dephase (phaseMat (convertMatrix q))) =
    seedCorner (seedOf (cornerTheta (convertMatrix q) e e)) at eq
  rw [eq]
  apply congrArg seedCorner
  funext j
  apply Subtype.ext
  simp only [seedOf, Circle.coe_exp]
  have read : cornerTheta (convertMatrix q) e e j = seedRead j q := by
    fin_cases j <;> rfl
  rw [read]
  exact (angles j).symm

/-- The four source tangent matrices before reindexing into the native union of two triples. -/
noncomputable def physicalFrame (s : Witness) (k : Fin 4) : Phase :=
  fun a b => (s.frame.u a b k : ℝ) / s.frame.den

private theorem physical_distance (s : Witness) (q : Phase) (w : Fin 4 → ℝ)
    (error : ‖flatten q - flatten (NormalGram.lift s.phases) -
      flatten (MatchedPhaseError.tangent (physicalFrame s) (sourcePoint w))‖ < (s.normal:ℝ)) :
    frob (convertMatrix q-MixedFourier.center s-tang (MixedFourier.dirs s) w-wind 0) ≤ (s.normal:ℝ) := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  let delta := MatchedPhaseError.tangent (physicalFrame s) (sourcePoint w)
  let raw := q - NormalGram.lift s.phases - delta
  rw [← map_sub, ← map_sub, ObservedSides.flatten_norm] at error
  change Real.sqrt (∑ a, ∑ b, (raw a b)^2) < _ at error
  have entry (i j : I6) :
      (convertMatrix q-MixedFourier.center s-tang (MixedFourier.dirs s) w-wind 0) i j =
        raw (e i) (e j) := by
    simp [convertMatrix,MixedFourier.center,MixedFourier.dirs,tang,wind,raw,delta,NormalGram.lift,
      MatchedPhaseError.tangent,physicalFrame,sourcePoint,e,Matrix.sum_apply,mul_comm]
    rfl
  rw [frob_eq_sqrt]
  simp only [sumsq,entry]
  have reindex := FourierEnclosureGeometry.sum_reindex e e (fun i j => (raw i j)^2)
  rw [reindex]
  exact error.le

/-- A physical whole-ball correction with its source Gram, four corner characters, and normal budget
supplies the original matched-representative field of any of the four pilot records. -/
theorem from_source_gram (i : Fin 4)
    (realizes : ∀ w : Fin 4 → ℝ, wnorm w ≤ ((Group00.records.get i).2.val.radius : ℝ) →
      let s := (Group00.records.get i).2.val
      let θ := fun j => ((chart i).theta j : ℝ)
      let M := (Rat.castHom ℝ).mapMatrix (chart i).frame
      ∃ q : Phase, gram q = (6:ℂ) • 1 ∧
        (∀ j, SideGram.cis ((θ+M.mulVec w) j) = SideGram.cis (seedRead j q)) ∧
        ‖flatten q - flatten (NormalGram.lift s.phases) -
          flatten (MatchedPhaseError.tangent (physicalFrame s) (sourcePoint w))‖ < (s.normal:ℝ)) :
    MatchedChart i := by
  apply chart_of_hadamards i
  intro w hw
  obtain ⟨q, g, angles, error⟩ := realizes w hw
  exact ⟨convertMatrix q, 0, physical_hadamard q g, physical_corner q _ angles, physical_distance _ q w error⟩

#print axioms from_source_gram
run_cmd do
  for ax in ← Lean.collectAxioms ``from_source_gram do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.SideSigns.Pilot
