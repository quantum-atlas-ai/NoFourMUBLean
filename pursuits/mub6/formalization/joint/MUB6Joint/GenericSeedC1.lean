import NoFourMUBs.SeedAtlas.Cert
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedRadicals
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.GenericSeedC1
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation ObservedSides FirstActualEnclosure SourceChartCoordinates
open SignatureContinuation SideGram SpecifiedSides
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine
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


/-- The signed physical representative relation at an arbitrary original seed angle. -/
def Represents (θ : Fin 4 → ℝ) (q : Phase) : Prop :=
  (∀ i j, Complex.normSq (phaseMatrix6 (gauge q) i j) = 1) ∧
  gram (gauge q) = (6 : ℂ) • (1 : CM) ∧
  (∀ i, phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1) ∧
  (phaseMatrix6 (gauge q)).submatrix front front = SideGram.E θ ∧
  (0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0) ∧
  ∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i) = 1) ∧
    (∀ j, Complex.normSq (c j) = 1) ∧
    ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j


theorem radical_pair {θ : Fin 4 → ℝ} {q : Phase} (rep : Represents θ q)
    (pos : 0 < Affine.strictR (SpecifiedSides.params θ)) :
    2 * (-sourcePsi (upperRight q)) =
      (MatchedRadicals.chi (SpecifiedSides.params θ) : ℂ) - (Real.sqrt (Affine.strictR (SpecifiedSides.params θ)) : ℂ) * Complex.I ∧
    2 * (-sourcePsi (lowerLeft q)) =
      (MatchedRadicals.chi (SpecifiedSides.params θ) : ℂ) + (Real.sqrt (Affine.strictR (SpecifiedSides.params θ)) : ℂ) * Complex.I := by
  obtain ⟨_,orth,_,cornerBlock,signs,_⟩ := rep
  have idem : gauge (gauge q) = gauge q := by
    ext i j : 1
    simp only [ObservedSides.gauge]
    ring
  have corn (i : Fin 4) : cis (θ i) = cis (ObservedSides.corner (gauge q) i) := by
    unfold ObservedSides.corner
    rw [idem]
    fin_cases i
    · exact (congrFun (congrFun cornerBlock (1:Fin 3)) (1:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (1:Fin 3)) (2:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (2:Fin 3)) (1:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (2:Fin 3)) (2:Fin 3)).symm
  have right : upperRight (gauge q) = upperRight q := by simp only [upperRight, idem]
  have lower : lowerLeft (gauge q) = lowerLeft q := by simp only [lowerLeft, idem]
  simpa only [right,lower] using MatchedRadicals.matched_pair (gauge q) θ orth corn pos
    (right.symm ▸ signs.1) (lower.symm ▸ signs.2)

/-- A representative in OQ coordinates satisfies the original matched matrix predicate,
with the source's positive orientation and explicit row and column phases. -/
theorem matches_source {θ : Fin 4 → ℝ} {q : Phase} (rep : Represents θ q)
    (pos : 0 < Affine.strictR (SpecifiedSides.params θ)) :
    0 < seedR (seedOf θ) ∧
      RepO 1 (seedOf θ) (phaseMat (convertMatrix q)) := by
  obtain ⟨eqB,eqC⟩ := radical_pair rep pos
  obtain ⟨unit,gramian,axes,corner,_,r,c,hr,hc,relation⟩ := rep
  let M := phaseMatrix6 (gauge q)
  let D := convertMatrix M
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have had : Hadamard6.IsHadamard D := kernel_gram M unit gramian
  have deph : Dephased D :=
    ⟨fun j => (axes (e j)).1, fun i => (axes (e i)).2⟩
  have lead : leadingBlock D = seedCorner (seedOf θ) :=
    corner.trans (source_corner _)
  have posOne : osgn (1 : ℤˣ) = 1 := by simp [osgn]
  have strict := (source_strict θ).symm ▸ pos
  have matched : MatchedO 1 (seedOf θ) D := by
    refine ⟨deph, lead, ?_, ?_⟩
    · rw [signature_neg, posOne, one_mul, source_strict, source_chi]
      exact eqB
    · rw [signature_neg, posOne, one_mul, source_strict, source_chi]
      exact eqC
  exact ⟨strict, D, had, matched, fun i => r (e i), fun j => c (e j),
    fun i => hr _, fun j => hc _, fun i j => relation (e i) (e j)⟩


/-- Build the original C1 field from a signed phase witness at every point
of the original closed chart ball. This does not assert the analytic witness
hypothesis; it is the common consumer for every positive-orientation seed. -/
theorem hC1_of_signed_phase (θ₀ : Fin 4 → ℝ) (Mθ : Matrix (Fin 4) (Fin 4) ℝ)
    (P : Phase) (U : Fin 4 → Phase) (r n : ℝ)
    (h : ∀ w : Fin 4 → ℝ, wnorm w ≤ r →
      0 < Affine.strictR (SpecifiedSides.params (θ₀ + Mθ *ᵥ w)) ∧
      ∃ q : Phase, Represents (θ₀ + Mθ *ᵥ w) q ∧
        Real.sqrt (∑ i : Fin 6, ∑ j : Fin 6,
          (q i j - P i j - ∑ k : Fin 4, w k * U k i j)^2) ≤ n)
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ r) :
    0 < seedR (seedOf (θ₀ + Mθ *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ,
        RepO 1 (seedOf (θ₀ + Mθ *ᵥ w)) (phaseMat Q) ∧
        frob (Q - convertMatrix P - tang (fun k => convertMatrix (U k)) w - wind N) ≤ n := by
  obtain ⟨strict, q, rep, err⟩ := h w hw
  obtain ⟨strict', matched⟩ := matches_source rep strict
  refine ⟨strict', convertMatrix q, 0, matched, ?_⟩
  rw [frob_eq_sqrt]
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  let f := fun (i j : Fin 6) => (q i j - P i j - ∑ k : Fin 4, w k * U k i j)^2
  have entry (i j : I6) :
      (convertMatrix q - convertMatrix P - tang (fun a => convertMatrix (U a)) w - wind 0) i j =
        q (e i) (e j) - P (e i) (e j) - ∑ k : Fin 4, w k * U k (e i) (e j) := by
    simp [convertMatrix, e, tang, wind, Matrix.sum_apply]
  simp only [sumsq, entry]
  change Real.sqrt (∑ i, ∑ j, f (e i) (e j)) ≤ _
  simp only [Equiv.sum_comp e]
  exact err

#print axioms hC1_of_signed_phase
run_cmd do
  for a in ← Lean.collectAxioms ``hC1_of_signed_phase do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do
      throwError "unexpected axiom {a}"

end MUB6Joint.GenericSeedC1
