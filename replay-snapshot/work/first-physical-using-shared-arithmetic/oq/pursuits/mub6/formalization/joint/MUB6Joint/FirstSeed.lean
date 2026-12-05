import NoFourMUBs.SeedAtlas.Cert
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedRadicals
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FirstSeed
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation ObservedSides FirstActualEnclosure SourceChartCoordinates
open Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)

/-- Reindex a six-by-six array using the paper's two blocks of three coordinates. -/
def convertMatrix {R : Type*} (M : Matrix (Fin 6) (Fin 6) R) : Matrix I6 I6 R :=
  M.submatrix (finSumFinEquiv : I6 ≃ Fin 6) finSumFinEquiv

private theorem kernel_gram (M : Matrix (Fin 6) (Fin 6) ℂ)
    (flat : ∀ i j, Complex.normSq (M i j) = 1) (gramian : M*Mᴴ = (6 : ℂ) • 1) :
    Hadamard6.IsHadamard (convertMatrix M) := by
  refine ⟨fun i j => flat _ _, ?_⟩
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  change M.submatrix e e * (M.submatrix e e)ᴴ = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv M Mᴴ e e e, gramian]
  change (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix e e = _
  rw [Matrix.submatrix_one_equiv]

private theorem source_corner (θ : Fin 4 → ℝ) : SideGram.E θ = seedCorner (seedOf θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SideGram.E, SideGram.phaseMatrix, SideGram.seedPhases, SideGram.cis, seedCorner,
      seedOf, Hadamard6.corner, Circle.coe_exp]

private theorem same_params (θ : Fin 4 → ℝ) :
    (fun i => (seedOf θ i : ℂ)) = SpecifiedSides.params θ := by
  funext i
  simp [seedOf, SpecifiedSides.params, SideGram.cis, Circle.coe_exp]

private theorem source_strict (θ : Fin 4 → ℝ) :
    seedR (seedOf θ) = Affine.strictR (SpecifiedSides.params θ) := by
  change Affine.strictR (fun i => (seedOf θ i : ℂ)) = _
  rw [same_params]

private theorem source_chi (θ : Fin 4 → ℝ) :
    seedChi (seedOf θ) = MatchedRadicals.chi (SpecifiedSides.params θ) := by
  rw [← same_params]
  let p := seedOf θ
  have j : PublishedSide.jS (seedS p) (seedT p) (seedRho p) = seedJ p := by
    unfold PublishedSide.jS seedJ
    congr 1
    rw [← Complex.conj_re (seedS p * seedRho p * star (seedT p))]
    simp [map_mul]
  change seedChi p = PublishedSide.chiS (seedS p) (seedT p) (seedRho p)
  simp only [PublishedSide.chiS, PublishedSide.pS, j, seedChi, seedP, seedX, seedY, seedZ]

private theorem signature_neg (M : Mat3) : sideSignature M = -(psi M) := by
  unfold sideSignature psi
  ring

/-- A representative in OQ coordinates satisfies the original matched matrix predicate,
with the source's positive orientation and explicit row and column phases. -/
theorem matches_source {w : Fin 4 → ℝ} {q : Phase} (rep : FirstCubic.represents w q)
    (pos : 0 < Affine.strictR (SpecifiedSides.params (physicalSeed w))) :
    0 < seedR (seedOf (physicalSeed w)) ∧
      RepO 1 (seedOf (physicalSeed w)) (phaseMat (convertMatrix q)) := by
  obtain ⟨eqB,eqC⟩ := MatchedRadicals.first_pair rep pos
  obtain ⟨unit,gramian,axes,corner,_,r,c,hr,hc,relation⟩ := rep
  let M := phaseMatrix6 (gauge q)
  let D := convertMatrix M
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have had : Hadamard6.IsHadamard D := kernel_gram M unit gramian
  have deph : Dephased D :=
    ⟨fun j => (axes (e j)).1, fun i => (axes (e i)).2⟩
  have lead : leadingBlock D = seedCorner (seedOf (physicalSeed w)) :=
    corner.trans (source_corner _)
  have posOne : osgn (1 : ℤˣ) = 1 := by simp [osgn]
  have strict := (source_strict (physicalSeed w)).symm ▸ pos
  have matched : MatchedO 1 (seedOf (physicalSeed w)) D := by
    refine ⟨deph, lead, ?_, ?_⟩
    · rw [signature_neg, posOne, one_mul, source_strict, source_chi]
      exact eqB
    · rw [signature_neg, posOne, one_mul, source_strict, source_chi]
      exact eqC
  exact ⟨strict, D, had, matched, fun i => r (e i), fun j => c (e j),
    fun i => hr _, fun j => hc _, fun i j => relation (e i) (e j)⟩

/-- The exact statement of the published hC1 field on the first released record. -/
theorem first_hC1 (w : Fin 4 → ℝ) (hw : wnorm w ≤ (originalRadius : ℝ)) :
    let θ₀ := rationalPoint Center.Seed0.horizontalTheta
    let Mθ := NormalGram.lift originalFrame
    let P := convertMatrix (NormalGram.lift StoredJacobian.Seed0.stored)
    let U := fun a => convertMatrix (storedDirections a)
    0 < seedR (seedOf (θ₀ + Mθ *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO 1 (seedOf (θ₀ + Mθ *ᵥ w)) (phaseMat Q) ∧
        frob (Q - P - tang U w - wind N) ≤ (WholeBall.Seed0.calibrated.budget : ℝ) := by
  dsimp only
  obtain ⟨clearance, q, rep, err⟩ := FirstCubic.first_seed_witness w hw
  obtain ⟨strict, matched⟩ := matches_source rep (lt_trans (by norm_num : (0:ℝ) < 19) clearance)
  refine ⟨strict, convertMatrix q, 0, matched, ?_⟩
  rw [frob_eq_sqrt]
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  let f := fun (i j : Fin 6) => (q i j - NormalGram.lift StoredJacobian.Seed0.stored i j -
    MatchedPhaseError.tangent storedDirections (sourcePoint w) i j)^2
  have entry (i j : I6) :
      (convertMatrix q - convertMatrix (NormalGram.lift StoredJacobian.Seed0.stored) -
        tang (fun a => convertMatrix (storedDirections a)) w - wind 0) i j =
        q (e i) (e j) - NormalGram.lift StoredJacobian.Seed0.stored (e i) (e j) -
        MatchedPhaseError.tangent storedDirections (sourcePoint w) (e i) (e j) := by
    simp [convertMatrix, e, tang, MatchedPhaseError.tangent, sourcePoint, wind, Matrix.sum_apply]
  simp only [sumsq, entry]
  change Real.sqrt (∑ i, ∑ j, f (e i) (e j)) ≤ _
  simp only [Equiv.sum_comp e]
  exact err.le

#print axioms first_hC1
run_cmd do
  for a in ← Lean.collectAxioms ``first_hC1 do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end MUB6Joint.FirstSeed
