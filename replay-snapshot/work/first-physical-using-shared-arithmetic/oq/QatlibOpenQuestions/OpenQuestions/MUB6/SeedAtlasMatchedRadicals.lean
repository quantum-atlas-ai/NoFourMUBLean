module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalWitness

/-!
# The two oriented complex roots on the released first seed
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.MatchedRadicals
open Matrix ComplexConjugate
open QatlibOpenQuestions.MUB6.SeedSide
open GramContinuation SpecifiedSides SignatureContinuation PublishedSide
open Orientation SideGram ObservedSides Neighborhood Neighborhood.Seed0 SourceChartCoordinates
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine

/-- The real coefficient in the quadratic satisfied by either side signature. -/
noncomputable def chi (p : Fin 4 → ℂ) : ℝ :=
  chiS (sH (p 0) (p 1)) (sH (p 2) (p 3)) (rH (p 0) (p 1) (p 2) (p 3))

private theorem transpose_chi (p : Fin 4 → ℂ) (unit : ∀ i, Complex.normSq (p i) = 1) :
    chi p = chi (swapSeed p) :=
  congrFun (transpose_atoms _ _ _ _ (unit 0) (unit 1) (unit 2) (unit 3)) 2

private theorem signature_eq (z : Space) :
    TS (firstRow z) (secondRow z) = -sourcePsi (B z) := by
  have unit : Complex.normSq (fullProduct (phase z)) = 1 := by
    simp [fullProduct, phase, Complex.normSq_eq_norm_sq]
  rw [sourcePsi_horizontal, B, signature, permanent_formula, det_formula, product_formula,
    div_eq_mul_inv, ← conj_eq_inv unit]
  simp [TS, piS, hS, uS, firstRow, secondRow, positiveTerms, negativeTerms, fullProduct, map_mul]
  ring

private theorem components {p : Fin 4 → ℂ} {z : Space}
    (mom : Matches p (firstRow z) (secondRow z)) (pos : 0 < strictR p) :
    2 * (-sourcePsi (B z)).re = chi p ∧ (2 * (-sourcePsi (B z)).im)^2 = strictR p := by
  obtain ⟨hx,hy⟩ := rows_unit z
  have disc := matched_discriminant mom
  have root := (TS_root hx hy (nonsingular_of_strict hx hy (disc ▸ pos))).2
  have realEq := congrArg Complex.re root
  have square := signature_square hx hy mom pos
  obtain ⟨hs,ht,hr⟩ := mom
  change sS (firstRow z) = sH (p 0) (p 1) at hs
  change sS (secondRow z) = sH (p 2) (p 3) at ht
  change rS (firstRow z) (secondRow z) = rH (p 0) (p 1) (p 2) (p 3) at hr
  rw [← signature_eq]
  constructor
  · simpa only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, hs, ht, hr, chi, two_mul] using realEq
  · rw [square]
    ring

/-- The published matching equations, with the same real coefficient and discriminant on both sides. -/
theorem matched_pair (q : Phase) (t : Fin 4 → ℝ) (orth : gram q = (6:ℂ) • (1:CM))
    (corn : ∀ i, cis (t i) = cis (corner q i)) (pos : 0 < strictR (params t))
    (right : 0 < (sourcePsi (upperRight q)).im) (lower : (sourcePsi (lowerLeft q)).im < 0) :
    2 * (-sourcePsi (upperRight q)) =
      (chi (params t) : ℂ) - (Real.sqrt (strictR (params t)) : ℂ) * Complex.I ∧
    2 * (-sourcePsi (lowerLeft q)) =
      (chi (params t) : ℂ) + (Real.sqrt (strictR (params t)) : ℂ) * Complex.I := by
  obtain ⟨h,v⟩ := both q t orth corn
  have unit (i : Fin 4) : Complex.normSq (params t i) = 1 := by
    simp [params, SideGram.cis, Complex.normSq_eq_norm_sq]
  have swapR := strict_transpose (params t) unit
  have swapChi := transpose_chi (params t) unit
  have hcomp := components (matches_of_zero h) pos
  have vmom := matches_of_zero v
  rw [transposed_params] at vmom
  have vcomp := components vmom (show 0 < strictR (swapSeed (params t)) by simpa only [swapR] using pos)
  change 2 * (-sourcePsi (B (side qᵀ))).re = chi (swapSeed (params t)) ∧
    (2 * (-sourcePsi (B (side qᵀ))).im)^2 = strictR (swapSeed (params t)) at vcomp
  rw [← swapChi, swapR] at vcomp
  rw [← upperRight_eq] at hcomp
  have low : sourcePsi (lowerLeft q) = sourcePsi (B (side qᵀ)) := by
    rw [lowerLeft_eq, sourcePsi_vertical, sourcePsi_horizontal]
  rw [← low] at vcomp
  obtain ⟨hr,hs⟩ := hcomp
  obtain ⟨vr,vs⟩ := vcomp
  have hsqrt := congrArg Real.sqrt hs
  have vsqrt := congrArg Real.sqrt vs
  rw [Real.sqrt_sq_eq_abs, abs_of_neg (by rw [Complex.neg_im]; linarith only [right])] at hsqrt
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (by rw [Complex.neg_im]; linarith only [lower])] at vsqrt
  constructor <;> apply Complex.ext
  · simpa using hr
  · have h : 2 * (-sourcePsi (upperRight q)).im = -Real.sqrt (strictR (params t)) := by
      linarith only [hsqrt]
    simpa using h
  · simpa using vr
  · simpa using vsqrt

/-- Any representative certified on the first ellipsoid satisfies both full complex equations. -/
theorem first_pair {w : Fin 4 → ℝ} {q : Phase} (rep : FirstCubic.represents w q)
    (pos : 0 < strictR (params (physicalSeed w))) :
    2 * (-sourcePsi (upperRight q)) =
      (chi (params (physicalSeed w)) : ℂ) - (Real.sqrt (strictR (params (physicalSeed w))) : ℂ) * Complex.I ∧
    2 * (-sourcePsi (lowerLeft q)) =
      (chi (params (physicalSeed w)) : ℂ) + (Real.sqrt (strictR (params (physicalSeed w))) : ℂ) * Complex.I := by
  obtain ⟨_,orth,_,cornerBlock,signs,_⟩ := rep
  have idem : gauge (gauge q) = gauge q := by
    ext i j : 1
    simp only [gauge]
    ring
  have corn (i : Fin 4) : cis (physicalSeed w i) = cis (corner (gauge q) i) := by
    unfold corner
    rw [idem]
    fin_cases i
    · exact (congrFun (congrFun cornerBlock (1:Fin 3)) (1:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (1:Fin 3)) (2:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (2:Fin 3)) (1:Fin 3)).symm
    · exact (congrFun (congrFun cornerBlock (2:Fin 3)) (2:Fin 3)).symm
  have right : upperRight (gauge q) = upperRight q := by simp only [upperRight, idem]
  have lower : lowerLeft (gauge q) = lowerLeft q := by simp only [lowerLeft, idem]
  simpa only [right,lower] using matched_pair (gauge q) (physicalSeed w) orth corn pos
    (right.symm ▸ signs.1) (lower.symm ▸ signs.2)

/-- On the whole released first ellipsoid a single representative realizes the two exact
oriented roots and the published phase-error budget simultaneously. -/
theorem first_seed_roots (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ (originalRadius : ℝ)) :
    let p := params (physicalSeed w)
    19 < strictR p ∧ ∃ q : Phase, FirstCubic.represents w q ∧
      2 * (-sourcePsi (upperRight q)) = (chi p : ℂ) - (Real.sqrt (strictR p) : ℂ) * Complex.I ∧
      2 * (-sourcePsi (lowerLeft q)) = (chi p : ℂ) + (Real.sqrt (strictR p) : ℂ) * Complex.I ∧
      Real.sqrt (∑ i, ∑ j, (q i j - NormalGram.lift StoredJacobian.Seed0.stored i j -
        MatchedPhaseError.tangent FirstActualEnclosure.storedDirections (sourcePoint w) i j)^2) <
        (WholeBall.Seed0.calibrated.budget : ℝ) := by
  obtain ⟨strict,q,rep,err⟩ := FirstCubic.first_seed_witness w hw
  obtain ⟨h,v⟩ := first_pair rep (lt_trans (by norm_num : (0:ℝ) < 19) strict)
  exact ⟨strict,q,rep,h,v,err⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.MatchedRadicals
