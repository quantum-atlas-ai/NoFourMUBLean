module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAnchoredSignatures
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure

/-!
# Both prescribed source signs for the very same calibrated closed-ball graph
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Filter
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
open GramContinuation SourceChartCoordinates MatchedChart PhysicalNormalMap ProjectedPredictor
open MatchedPhaseError (flatten tangent quadratic)
open QatlibOpenQuestions.MUB6.SeedSide
open SideGram Neighborhood.Seed0 SignatureContinuation ForcedCompletion.Seed0
open SourceEnclosure

noncomputable def sourceFrame : SeedMatrix := fun i j => (originalFrame i j : ℝ)

noncomputable def sourcePoint (w : Fin 4 → ℝ) : Parameters :=
  WithLp.toLp 2 w

theorem source_domain (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ i, w i^2) ≤ (originalRadius:ℝ)) :
    sourcePoint w ∈ domain := by
  change dist (sourcePoint w) 0 ≤ _
  rw [dist_zero_right,EuclideanSpace.norm_eq]
  simpa only [sourcePoint,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using hw

/-- The released Frobenius norm is the square root of precisely this double sum. -/
theorem flatten_norm (m : Phase) : ‖flatten m‖ = Real.sqrt (∑ i, ∑ j, (m i j)^2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]
  rfl

/-- The first chart fits the published winding allowance with the zero integer matrix. -/
theorem source_phase_error {p stored delta : Phase} {bound : ℝ}
    (h : ‖flatten p-flatten stored-flatten delta‖ < bound) :
    ∃ n : Matrix (Fin 6) (Fin 6) ℤ, Real.sqrt (∑ i, ∑ j,
      (p i j - stored i j - delta i j - 2*Real.pi*(n i j:ℝ))^2) ≤ bound := by
  refine ⟨0,?_⟩
  rw [←map_sub,←map_sub,flatten_norm] at h
  simpa only [Matrix.zero_apply,Int.cast_zero,mul_zero,sub_zero,Matrix.sub_apply] using h.le

set_option maxHeartbeats 1000000 in
theorem chart_continuousOn (q : Phase) (u : Directions4) (h : Hessian4) (f : Parameters → Normal)
    (hf : ContinuousOn f domain) : ContinuousOn (fun p => chart q u h p (f p)) domain := by
  have joint : Continuous (fun v : Parameters × Normal => chart q u h v.1 v.2) := by
    apply continuous_matrix
    intro i j
    simp only [chart,ProjectedGram.phaseAt,coordinates,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have pair : ContinuousOn (fun p : Parameters => (p,f p)) domain := (continuousOn_id' domain).prodMk hf
  exact joint.comp_continuousOn' (f := fun p : Parameters => (p,f p)) pair

/-- All physical inputs used by the original matchedO_of_signs and RowColEquiv
at one point of the ball, with the actual two subblocks of the same dephased matrix. -/
theorem physical_representative (q : Phase) (t : Fin 4 → ℝ)
    (g : gram q = (6:ℂ) • (1:CM))
    (seed : ∀ i, cis (t i) = cis (seedRead i q))
    (sig : 2 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < -2) :
    (∀ i j, Complex.normSq (phaseMatrix6 (gauge q) i j)=1) ∧
    gram (gauge q) = (6:ℂ) • (1:CM) ∧
    (∀ i, phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1) ∧
    (phaseMatrix6 (gauge q)).submatrix front front = E t ∧
    (0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0) ∧
    ∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i)=1) ∧ (∀ j, Complex.normSq (c j)=1) ∧
      ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j := by
  refine ⟨?_,gauge_gram q g,axes q,?_,⟨lt_trans (by norm_num) sig.1,lt_trans sig.2 (by norm_num)⟩,
    row_column_witness q⟩
  · intro i j
    simp [phaseMatrix6,cis,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  · exact (seed_block q t (fun i => (seed i).trans (congrArg cis (corner_eq_source q i).symm))).symm

/-- The two named specializations use their own Jacobian and residual hypotheses,
and the same real phase, signed physical blocks, and published phase envelope. -/
abbrev SignedEnclosureContract (conv : PublishedProjection.RowConvention) : Prop :=
  ∀ (w : Weights) (q : Phase) (a : TangentNormal) (b : QuadraticNormal)
    (h v : Parameters → Space) (d : Parameters → M3) (storedCenter : Phase) (storedU : Directions4)
    (_jac : ∀ p ∈ domain, ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ
        (projectionWith conv w (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (_res : ∀ p ∈ domain,
      ‖projectionWith conv w (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b) (p,0)‖ ≤
        (WholeBall.Seed0.calibrated.residual:ℝ))
    (_hc : ContinuousAt (fun p => joinBlocks (E (physicalSeed (fun i => p i))) (B (h p)) (C (v p)) (d p)) 0)
    (_base : joinBlocks (E (physicalSeed (fun i => (0:Parameters) i))) (B (h 0)) (C (v 0)) (d 0) = phaseMatrix6 q)
    (_physical : ∀ᶠ p in 𝓝 (0:Parameters),
        let m := joinBlocks (E (physicalSeed (fun i => p i))) (B (h p)) (C (v p)) (d p)
        (∀ i j, ‖m i j‖ = 1) ∧ m * mᴴ = (6:ℂ) • (1:CM))
    (_h2 : ∀ p ∈ domain, ‖flatten (quadratic (quadraticColumn b) p)‖ ≤
      (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2)
    (_center : ‖flatten (NormalBasis.horizontal q)-flatten storedCenter‖ ≤ (WholeBall.Seed0.calibrated.gapP:ℝ))
    (_first : ∀ p ∈ domain,
      ‖flatten (tangent (tangentColumn sourceFrame a) p)-flatten (tangent storedU p)‖ ≤
        (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ))
    (_hh : h 0 ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (_hv : v 0 ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε),
    ∃ f : Parameters → Normal, f 0 = 0 ∧ ContinuousOn f domain ∧
      AnalyticOnNhd ℝ f (ball 0 (originalRadius:ℝ)) ∧ ∀ p∈domain,
        let phase := chart (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖=1) ∧ gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (physicalSeed (fun j => p j) i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ <
          (WholeBall.Seed0.calibrated.budget:ℝ) ∧
        2 < (sourcePsi (upperRight phase)).im ∧ (sourcePsi (lowerLeft phase)).im < -2

set_option maxHeartbeats 1000000 in
theorem certified_signed_enclosure (conv : PublishedProjection.RowConvention) :
    SignedEnclosureContract conv := by
  intro w q a b h v d storedCenter storedU jac res hc base physical h2 center first hh hv
  obtain ⟨f,f0,anchor,fc,fa,spec⟩ := certified_enclosure conv w q
    (rationalPoint Center.Seed0.horizontalTheta) sourceFrame a b (fun p => B (h p)) (fun p => C (v p))
    d storedCenter storedU jac res hc base physical h2 center first
  let Q (p : Parameters) := chart (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b) p (f p)
  have signs := from_matched_center Q (chart_continuousOn _ _ _ f fc) (fun p hp => (spec p hp).2.1)
    (fun p hp => (spec p hp).2.2.1) (h 0) (v 0) hh hv _ (d 0) q base anchor
  refine ⟨f,f0,fc,fa,?_⟩
  intro p hp
  obtain ⟨unit,orth,seed,err⟩ := spec p hp
  exact ⟨unit,orth,seed,err,signs p hp⟩

/-- The first-column-relative convention used by the initial physical phase chart. -/
theorem signed_enclosure (w : Weights) (q : Phase) (a : TangentNormal) (b : QuadraticNormal)
    (h v : Parameters → Space) (d : Parameters → M3) (storedCenter : Phase) (storedU : Directions4)
    (jac : ∀ p ∈ domain, ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ
        (projection w (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ domain,
      ‖projection w (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b) (p,0)‖ ≤
        (WholeBall.Seed0.calibrated.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (physicalSeed (fun i => p i))) (B (h p)) (C (v p)) (d p)) 0)
    (base : joinBlocks (E (physicalSeed (fun i => (0:Parameters) i))) (B (h 0)) (C (v 0)) (d 0) = phaseMatrix6 q)
    (physical : ∀ᶠ p in 𝓝 (0:Parameters),
        let m := joinBlocks (E (physicalSeed (fun i => p i))) (B (h p)) (C (v p)) (d p)
        (∀ i j, ‖m i j‖ = 1) ∧ m * mᴴ = (6:ℂ) • (1:CM))
    (h2 : ∀ p ∈ domain, ‖flatten (quadratic (quadraticColumn b) p)‖ ≤
      (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2)
    (center : ‖flatten (NormalBasis.horizontal q)-flatten storedCenter‖ ≤ (WholeBall.Seed0.calibrated.gapP:ℝ))
    (first : ∀ p ∈ domain,
      ‖flatten (tangent (tangentColumn sourceFrame a) p)-flatten (tangent storedU p)‖ ≤
        (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ))
    (hh : h 0 ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v 0 ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε) :
    ∃ f : Parameters → Normal, f 0 = 0 ∧ ContinuousOn f domain ∧
      AnalyticOnNhd ℝ f (ball 0 (originalRadius:ℝ)) ∧ ∀ p∈domain,
        let phase := chart (NormalBasis.horizontal q) (tangentColumn sourceFrame a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖=1) ∧ gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (physicalSeed (fun j => p j) i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ <
          (WholeBall.Seed0.calibrated.budget:ℝ) ∧
        2 < (sourcePsi (upperRight phase)).im ∧ (sourcePsi (lowerLeft phase)).im < -2 :=
  certified_signed_enclosure .relativeToFirstColumn w q a b h v d storedCenter storedU
    jac res hc base physical h2 center first hh hv

/-- The exact raw differences used by the source's wholeball.py for Uₑ, H₂ and W. -/
theorem published_signed_enclosure : SignedEnclosureContract .direct :=
  certified_signed_enclosure .direct

end QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
