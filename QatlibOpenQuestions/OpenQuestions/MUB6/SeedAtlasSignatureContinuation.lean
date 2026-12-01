module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTransposeDiscriminant
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSpecifiedSides
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorCoordinates
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
# The true first seed's horizontal and vertical orientations persist throughout its original ellipsoid
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric Set ComplexConjugate
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine
open Neighborhood.Seed0 Neighborhood Orientation SideGram SpecifiedSides PublishedSide

abbrev ParameterSpace := EuclideanSpace ℝ (Fin 4)
noncomputable def domain := closedBall (0:ParameterSpace) (originalRadius:ℝ)

theorem nonsingular_of_strict {x y : Row}
    (hx : ∀j, Complex.normSq (x j)=1) (hy : ∀j, Complex.normSq (y j)=1)
    (positive : 0<RS (sS x) (sS y) (rS x y)) : hS x y≠0 := by
  obtain ⟨_,_,_,g⟩ := side_identities hx hy
  intro h
  rw [h,map_zero,Complex.ofReal_zero] at g
  have zg : gS (sS x) (sS y) (rS x y)=0 := by exact_mod_cast g.symm
  unfold RS at positive
  rw [zg] at positive
  nlinarith only [positive,sq_nonneg (chiS (sS x) (sS y) (rS x y))]

theorem matched_discriminant {p : Fin 4→ℂ} {x y : Row}
    (hm : Matches p x y) : RS (sS x) (sS y) (rS x y)=strictR p := by
  obtain ⟨hs,ht,hr⟩ := hm
  change sS x=sH (p 0) (p 1) at hs
  change sS y=sH (p 2) (p 3) at ht
  change rS x y=rH (p 0) (p 1) (p 2) (p 3) at hr
  rw [hs,ht,hr,strict_eq_side]

theorem signature_square {p : Fin 4→ℂ} {x y : Row} (hx : ∀j, Complex.normSq (x j)=1)
    (hy : ∀j, Complex.normSq (y j)=1) (hm : Matches p x y) (hr : 0<strictR p) :
    strictR p=4*(TS x y).im^2 := by
  have eq:=matched_discriminant hm
  exact eq.symm.trans (RS_eq_im_sq hx hy (nonsingular_of_strict hx hy (eq ▸ hr)))

noncomputable def sideImag (z : Space) : ℝ := (TS (firstRow z) (secondRow z)).im

theorem sideImag_eq (z : Space) : sideImag z= -(signature (B z)).im := sideT_im z

set_option maxHeartbeats 1200000 in
theorem sideImag_continuous : Continuous sideImag := by
  have h (j : Fin 6) : Continuous (fun z : Space => phase z j) := by unfold phase; fun_prop
  have t : Continuous (fun q : Row×Row => (TS q.1 q.2).im) := by unfold TS piS hS uS; fun_prop
  have one : Continuous firstRow := by
    apply continuous_pi
    intro j
    fin_cases j <;> exact h _
  have two : Continuous secondRow := by
    apply continuous_pi
    intro j
    fin_cases j <;> exact h _
  have xy : Continuous (fun z : Space => (firstRow z,secondRow z)) := one.prodMk two
  change Continuous ((fun q : Row×Row => (TS q.1 q.2).im) ∘ (fun z : Space => (firstRow z,secondRow z)))
  exact t.comp xy

/-- The exact permutation order and denominator-free product in the release's SeedAtlas.psi. -/
noncomputable def sourcePsi (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (∑ σ : Equiv.Perm (Fin 3), ∏ i, M i (σ i))*M.det^2*(∏ i, ∏ j, star (M i j))

theorem sourcePsi_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (unit : ∀ i j, Complex.normSq (M i j)=1) :
    sourcePsi M=signature M := by
  have perm : (∑ σ : Equiv.Perm (Fin 3), ∏ i, M i (σ i)) = M.permanent :=
    Matrix.permanent_transpose M
  have inv (i j) : star (M i j)=(M i j)⁻¹ := conj_eq_inv (unit _ _)
  simp only [sourcePsi,signature,perm,inv,Finset.prod_inv_distrib,div_eq_mul_inv]

theorem signature_transpose (M : Matrix (Fin 3) (Fin 3) ℂ) : signature Mᵀ=signature M := by
  rw [signature,signature,Matrix.permanent_transpose,Matrix.det_transpose]
  congr 1
  exact Finset.prod_comm

theorem sourcePsi_horizontal (z : Space) : sourcePsi (B z)=signature (B z) :=
  sourcePsi_eq _ (side_entries_unit z)

theorem sourcePsi_vertical (z : Space) : sourcePsi (C z)=signature (B z) := by
  have unit (i j : Fin 3) : Complex.normSq (C z i j)=1 := side_entries_unit z j i
  exact (sourcePsi_eq (C z) unit).trans (signature_transpose (B z))

private theorem radius_nonneg : 0≤(originalRadius:ℝ) := by
  exact_mod_cast (show 0≤originalRadius by decide +kernel)

private theorem positive_persists (f : ParameterSpace→ℝ) (hf : ContinuousOn f domain)
    (h0 : 0<f 0) (away : ∀ p∈domain, 2 < |f p|) : ∀ p∈domain, 2<f p := by
  have in0 : (0:ParameterSpace)∈domain := mem_closedBall_self radius_nonneg
  have connected : IsPreconnected domain := (convex_closedBall (0:ParameterSpace) (originalRadius:ℝ)).isPreconnected
  intro p hp
  by_cases ppos : 0<f p
  · simpa only [abs_of_pos ppos] using away p hp
  obtain ⟨q,hq,atq⟩ := connected.intermediate_value hp in0 hf
    (show (0:ℝ)∈Icc (f p) (f 0) from ⟨le_of_not_gt ppos,h0.le⟩)
  have bad:=away q hq
  rw [atq,abs_zero] at bad
  linarith only [bad]

private theorem clearance {v : ℝ} (h : 19<4*v^2) : 2 < |v| := by
  by_contra! ne
  have bound := mul_le_mul ne ne (abs_nonneg v) (show (0:ℝ)≤2 by norm_num)
  rw [←sq, sq_abs] at bound
  nlinarith only [h,bound]

/-- A gauge-independent choice of the two signs at the center fixes the whole closed ball. -/
theorem orientation_of_center_signs (horizontalBranch verticalBranch : ParameterSpace→Space)
    (strict : ∀p∈domain, 19<strictR (params (physicalSeed (fun i => p i))))
    (hc : ContinuousOn horizontalBranch domain) (vc : ContinuousOn verticalBranch domain)
    (he : ∀ p∈domain, equations (physicalSeed (fun i => p i)) (horizontalBranch p)=0)
    (ve : ∀ p∈domain, equations (transposeSeed (physicalSeed (fun i => p i))) (verticalBranch p)=0)
    (h0 : 0 < (signature (B (horizontalBranch 0))).im)
    (v0 : (signature (B (verticalBranch 0))).im < 0) :
    ∀ p∈domain, 2<(signature (B (horizontalBranch p))).im ∧ (signature (B (verticalBranch p))).im < -2 := by
  let f (p : ParameterSpace) := -sideImag (horizontalBranch p)
  let g (p : ParameterSpace) := sideImag (verticalBranch p)
  have hh : ContinuousOn f domain := (sideImag_continuous.comp_continuousOn hc).neg
  have vv : ContinuousOn g domain := sideImag_continuous.comp_continuousOn vc
  have a0 : 0<f 0 := by
    change 0 < -sideImag _
    rw [sideImag_eq,neg_neg]
    exact h0
  have b0 : 0<g 0 := by
    change 0 < sideImag _
    rw [sideImag_eq,neg_pos]
    exact v0
  have far (p : ParameterSpace) (hp : p∈domain) : 2 < |f p| ∧ 2 < |g p| := by
    let ρ:=params (physicalSeed (fun i => p i))
    have unit (j) : Complex.normSq (ρ j)=1 := by simp [ρ,params,cis,Complex.normSq_eq_norm_sq]
    have one : 19<strictR ρ := strict p hp
    have two : 19<strictR (swapSeed ρ) := by rw [strict_transpose _ unit]; exact one
    have both := And.intro one two
    let h:=horizontalBranch p
    let v:=verticalBranch p
    have hm : Matches ρ (firstRow h) (secondRow h) := matches_of_zero (he p hp)
    have vm : Matches (swapSeed ρ) (firstRow v) (secondRow v) := by
      have m:=matches_of_zero (ve p hp)
      rw [transposed_params] at m
      exact m
    have sqh:=signature_square (rows_unit h).1 (rows_unit h).2 hm (lt_trans (by norm_num) both.1)
    have sqv:=signature_square (rows_unit v).1 (rows_unit v).2 vm (lt_trans (by norm_num) both.2)
    have ah := clearance (both.1.trans_eq sqh)
    have av := clearance (both.2.trans_eq sqv)
    exact ⟨by simpa only [f,abs_neg,sideImag,h] using ah,av⟩
  intro p hp
  have left:=positive_persists f hh a0 (fun i hi => (far i hi).1) p hp
  have right:=positive_persists g vv b0 (fun i hi => (far i hi).2) p hp
  change 2 < -sideImag _ at left
  change 2 < sideImag _ at right
  rw [sideImag_eq,neg_neg] at left
  rw [sideImag_eq] at right
  exact ⟨left,by linarith only [right]⟩

/-- Only the actual six equations for each side and the initial prescribed tubes are needed.
Both resulting source signatures stay more than two units away from the real locus. -/
theorem orientation_of_bound (horizontalBranch verticalBranch : ParameterSpace→Space)
    (strict : ∀p∈domain, 19<strictR (params (physicalSeed (fun i => p i))))
    (hc : ContinuousOn horizontalBranch domain) (vc : ContinuousOn verticalBranch domain)
    (he : ∀ p∈domain, equations (physicalSeed (fun i => p i)) (horizontalBranch p)=0)
    (ve : ∀ p∈domain, equations (transposeSeed (physicalSeed (fun i => p i))) (verticalBranch p)=0)
    (h0 : horizontalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (v0 : verticalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε) :
    ∀ p∈domain, 2<(signature (B (horizontalBranch p))).im ∧ (signature (B (verticalBranch p))).im < -2 :=
  orientation_of_center_signs horizontalBranch verticalBranch strict hc vc he ve
    (Orientation.Seed0.horizontal_orientation _ h0).2 (Orientation.Seed0.vertical_orientation _ v0).2

end QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation
