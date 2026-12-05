import MUB6Joint.PilotBox.Cap2346Subdiv.Linear
import MUB6Joint.PilotBox.Cap2346Subdiv.Hessian
import MUB6Joint.PilotBox.CapPolynomialPhase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxQuadratic CapPolynomialPhase Matrix
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open MatchedPhaseError (flatten)
open SourceChartCoordinates (quadraticColumn)
open scoped BigOperators

/-- The released phase table used in the cap computation. -/
noncomputable def storedPhase : Phase := fun i j => (Group00.seed2346.phases i j : ℝ)

/-- The target chart applied to all real source phase matrices. -/
noncomputable def targetRead : Readout :=
  (Matrix.toEuclideanLin (Matrix.of fun i (p : NormalBasis.Cell) =>
    (Cap2346Output.phaseData i ⟨6*p.1.val+p.2.val, by omega⟩ : ℝ) / Cap2346Output.phaseScale)).comp flatten

/-- The original affine target change includes the target center and the exact winding. -/
noncomputable def targetOffset (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i =>
    ∑ j, (targetInverse i j : ℝ) * (2 * t * (capWinding j : ℝ) - (targetCenter j : ℝ)))

/-- Real evaluation of the same rational phase readout. -/
theorem read_cast (P : Fin 6 → Fin 6 → ℚ) (i : Fin 4) :
    targetRead (fun s k => (P s k : ℝ)) i = (readRat P i : ℝ) := by
  change (∑ p : NormalBasis.Cell,
      ((Cap2346Output.phaseData i ⟨6*p.1.val+p.2.val, by omega⟩ : ℝ) / Cap2346Output.phaseScale) *
        (P p.1 p.2 : ℝ)) = _
  simp only [readRat, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div]

private theorem fits_real {b : Range} {a : ℚ} (h : fitsRat b a) :
    b.Mem ((capFit.scale : ℝ) * (a : ℝ)) := by
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem const_cast (t : ℚ) (i : Fin 4) :
    constant targetRead storedPhase (targetOffset (t : ℝ)) i = (originRat t i : ℝ) := by
  unfold constant storedPhase
  rw [PiLp.add_apply, read_cast]
  change (readRat Group00.seed2346.phases i : ℝ) +
      ∑ j, (targetInverse i j : ℝ) * (2 * (t : ℝ) * (capWinding j : ℝ) - (targetCenter j : ℝ)) = _
  simp only [originRat, offsetRat, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_intCast, Rat.cast_ofNat]

/-- The actual winding lies inside every interval containing both rational winding endpoints
after applying the same scale and affine displacement. -/
theorem constant_mem (i : Fin 4) (s shift : ℝ) (b : Range)
    (left : b.Mem (s * ((originRat piLow i : ℝ) - shift)))
    (right : b.Mem (s * ((originRat piHigh i : ℝ) - shift))) :
    b.Mem (s * (constant targetRead storedPhase (targetOffset Real.pi) i - shift)) := by
  have lo : (piLow : ℝ) ≤ Real.pi := by
    exact le_trans (by norm_num [piLow]) Real.pi_gt_d20.le
  have hi : Real.pi ≤ (piHigh : ℝ) := by
    exact le_trans Real.pi_lt_d20.le (by norm_num [piHigh])
  have gap : (0 : ℝ) < (piHigh : ℝ) - (piLow : ℝ) := by norm_num [piHigh, piLow]
  let a := (Real.pi - (piLow : ℝ)) / ((piHigh : ℝ) - (piLow : ℝ))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr lo) gap.le
  have hb : a ≤ 1 := (div_le_one gap).mpr (sub_le_sub_right hi _)
  have p : Real.pi = (1-a) * (piLow : ℝ) + a * (piHigh : ℝ) := by
    have e : a * ((piHigh : ℝ) - (piLow : ℝ)) = Real.pi - (piLow : ℝ) :=
      div_mul_cancel₀ _ gap.ne'
    linear_combination -e
  have affine : s * (constant targetRead storedPhase (targetOffset Real.pi) i - shift) =
      (1-a) * (s * ((originRat piLow i : ℝ) - shift)) +
        a * (s * ((originRat piHigh i : ℝ) - shift)) := by
    simp only [← const_cast, constant, PiLp.add_apply]
    have off (t : ℝ) : targetOffset t i =
        ∑ j, (targetInverse i j : ℝ) * (2 * t * (capWinding j : ℝ) - (targetCenter j : ℝ)) := rfl
    simp only [off]
    have sum_eq :
        (∑ j, (targetInverse i j : ℝ) * (2 * Real.pi * (capWinding j : ℝ) - (targetCenter j : ℝ))) =
        (1-a) * (∑ j, (targetInverse i j : ℝ) *
          (2 * (piLow : ℝ) * (capWinding j : ℝ) - (targetCenter j : ℝ))) +
        a * (∑ j, (targetInverse i j : ℝ) *
          (2 * (piHigh : ℝ) * (capWinding j : ℝ) - (targetCenter j : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [p]
      ring
    rw [sum_eq]
    ring
  rw [affine]
  have wa : 0 ≤ 1-a := sub_nonneg.mpr hb
  constructor
  · have bound := add_le_add (mul_le_mul_of_nonneg_left left.1 wa) (mul_le_mul_of_nonneg_left right.1 ha)
    linarith only [bound]
  · have bound := add_le_add (mul_le_mul_of_nonneg_left left.2 wa) (mul_le_mul_of_nonneg_left right.2 ha)
    linarith only [bound]

/-- Convex interpolation of both exact endpoint checks encloses the original real winding. -/
theorem constant_real (i : Fin 4) :
    (capFit.constant i).Mem ((capFit.scale : ℝ) *
      constant targetRead storedPhase (targetOffset Real.pi) i) := by
  simpa only [sub_zero] using constant_mem i capFit.scale 0 (capFit.constant i)
    (by simpa only [sub_zero] using fits_real (origin_fits i).1)
    (by simpa only [sub_zero] using fits_real (origin_fits i).2)

/-- The physical tangent readout is the cast of the checked rational coefficient. -/
theorem linear_cast (i j : Fin 4) :
    linear targetRead (Group00.seed2346.radius : ℝ) TangentControl2346.phaseFrame i j =
      (linearRat i j : ℝ) := by
  unfold linear linearRat
  rw [Rat.cast_mul, ← read_cast]
  apply congrArg (fun x : Phase => (Group00.seed2346.radius : ℝ) * targetRead x i)
  funext a b
  simp only [TangentControl2346.phaseFrame, TangentCoordinates.ofScaled, Rat.cast_div, Rat.cast_intCast]

/-- Every coefficient of the original tangent enters the finite checker in its proved interval. -/
theorem linear_real (i j : Fin 4) :
    (capFit.linear i j).Mem ((capFit.scale : ℝ) *
      linear targetRead (Group00.seed2346.radius : ℝ) TangentControl2346.phaseFrame i j) := by
  rw [linear_cast]
  exact fits_real (linear_fits i j)

/-- The readout of the physical Hessian is the same checked rational coefficient. -/
theorem ordered_real (i j k : Fin 4) :
    targetRead (quadraticColumn QuadraticFrameNorm.columns2346 j k) i = (orderedRat i j k : ℝ) := by
  rw [← QuadraticPhysical2346.phase_column]
  unfold orderedRat
  rw [← read_cast]
  apply congrArg (fun x : Phase => targetRead x i)
  funext a b
  simp only [FirstOrderGram.phaseColumns, Rat.cast_div, Rat.cast_intCast]

/-- The ten real coefficients of the physical Hessian are the checked rational coefficients. -/
theorem second_cast (i : Fin 4) (k : Fin 10) :
    second targetRead (Group00.seed2346.radius : ℝ)
      (quadraticColumn QuadraticFrameNorm.columns2346) i k = (secondRat i k : ℝ) := by
  unfold second combine secondRat
  cases monomial k with
  | mk a b =>
    by_cases e : a = b
    · simp only [ite_eq_left e, Rat.cast_pow, Rat.cast_mul, Rat.cast_div,
        Rat.cast_ofNat, ordered_real]
    · simp only [ite_eq_right e, Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
        Rat.cast_ofNat, ordered_real]

/-- Every physical Hessian coefficient enters the finite checker in its proved interval. -/
theorem second_real (i : Fin 4) (k : Fin 10) :
    (capFit.quadratic i k).Mem ((capFit.scale : ℝ) *
      second targetRead (Group00.seed2346.radius : ℝ)
        (quadraticColumn QuadraticFrameNorm.columns2346) i k) := by
  rw [second_cast]
  exact fits_real (second_fits i k)

#print axioms constant_real
#print axioms linear_real
#print axioms second_real
run_cmd do
  for decl in [``constant_real, ``linear_real, ``second_real] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
