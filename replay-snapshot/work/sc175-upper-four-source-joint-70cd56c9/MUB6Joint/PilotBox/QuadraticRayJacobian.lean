import MUB6Joint.PilotBox.JacobianTaylor
import MUB6Joint.PilotBox.QuadraticJetMajorant
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace MUB6Joint.PilotBox.QuadraticRayJacobian
open Matrix Polynomial Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta mixed bilinear factors)
open ProjectedPredictor (Coefficients Normal projected projected_deriv)
open HigherJets (project stepWeights step_norm rotate tailNorm)
open MatchedPhaseError (flatten)

/-- The fixed differentiation direction multiplies each row weight by its phase derivative. -/
noncomputable def normalWeight (z : Coefficients) (d : Phase) : Coefficients :=
  fun i k => Complex.I * (delta d i k : ℂ) * z i k

/-- Third ray derivative of the normal differential along a quadratic predictor. -/
theorem third_formula (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b d : Phase) (t : ℝ) :
    let v := a+t • b
    let p := stepWeights z a b t
    projected w (normalWeight z d) (delta a) (delta b) 3 t =
      project w (mixed p v v [v,d]) - (3 : ℝ) • project w (mixed (rotate p) v b [d]) := by
  dsimp only
  change project w (fun i => PredictorJets.row (normalWeight z d i) (delta a i) (delta b i) 3 t) = _
  rw [← map_smul, ← map_sub]
  apply congrArg (project w)
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, mixed,bilinear,PredictorJets.row]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c3 (b : ℂ) : PredictorJets.coeff b 3 = -(C (3*b)*X)-C Complex.I*X^3 := rfl
  have speed : delta (a+t • b) i k = delta a i k+t*delta b i k := by
    simp only [delta,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp only [normalWeight,PredictorJets.term,c3,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_neg,
    stepWeights,rotate,factors,speed]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- A uniform third derivative bound in the same physical projection used for the Jacobian. -/
theorem third_bound (w : Matrix (Fin 21) (Fin 30) ℝ)
    (norm_w : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b d : Phase) (u q c r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q) (hd : ‖flatten d‖ ≤ c)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := u + r*q
    ‖projected w (normalWeight z d) (delta a) (delta b) 3 t‖ ≤
      16*c*(7*s^3 + 15*s*q) := by
  let s := u+r*q
  let v := a+t • b
  let p := stepWeights z a b t
  have hv : ‖flatten v‖ ≤ s := by
    dsimp only [v]
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact add_le_add ha (mul_le_mul ht.2 hb (norm_nonneg _) (ht.1.trans ht.2))
  have q_pos : 0 ≤ q := (norm_nonneg _).trans hb
  have s_pos : 0 ≤ s := (norm_nonneg _).trans hv
  have hp (i k) : ‖p i k‖ ≤ 1 := step_norm z hz a b t i k
  have hr (i k) : ‖rotate p i k‖ ≤ 1 := by simpa [rotate,norm_mul] using hp i k
  have first : ‖project w (mixed p v v [v,d])‖ ≤ 16*7*s^3*c := by
    refine (QuadraticJetMajorant.mixed_operator w norm_w p hp v v [v,d] 7 (by norm_num)
      (by norm_num)).trans ?_
    simp only [tailNorm,mul_one]
    calc
      _ = 16*7*‖flatten v‖^3*‖flatten d‖ := by ring
      _ ≤ _ := by gcongr
  have second : ‖project w (mixed (rotate p) v b [d])‖ ≤ 16*5*s*q*c := by
    refine (QuadraticJetMajorant.mixed_operator w norm_w (rotate p) hr v b [d] 5 (by norm_num)
      (by norm_num)).trans ?_
    simpa only [tailNorm,mul_one] using (show 16*5*‖flatten v‖*‖flatten b‖*‖flatten d‖ ≤
      16*5*s*q*c by gcongr)
  rw [third_formula]
  change ‖project w (mixed p v v [v,d]) - (3:ℝ) • project w (mixed (rotate p) v b [d])‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact (add_le_add first (mul_le_mul_of_nonneg_left second (by norm_num))).trans_eq (by ring)

/-- The first two ray coefficients and the uniform third derivative bound the defect of the normal action. -/
theorem ray_defect (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients)
    (a b d : Phase) (v : Normal) (r c0 c1 c2 c3 : ℝ)
    (e0 : ‖v-projected w (normalWeight z d) (delta a) (delta b) 0 0‖ ≤ c0)
    (e1 : ‖projected w (normalWeight z d) (delta a) (delta b) 1 0‖ ≤ c1)
    (e2 : ‖projected w (normalWeight z d) (delta a) (delta b) 2 0‖ ≤ c2)
    (e3 : ∀ t ∈ Icc 0 r, ‖projected w (normalWeight z d) (delta a) (delta b) 3 t‖ ≤ c3)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖v-projected w (normalWeight z d) (delta a) (delta b) 0 t‖ ≤
      c0+c1*t+c2*t^2/2+c3*t^3/6 := by
  let F := projected w (normalWeight z d) (delta a) (delta b)
  let ray : Fin 4 → ℝ → Normal := ![fun s => F 0 s-v, F 1, F 2, F 3]
  have deriv (i : Fin 3) (s : ℝ) (_ : s ∈ Icc 0 r) :
      HasDerivAt (ray i.castSucc) (ray i.succ s) s := by
    fin_cases i
    · simpa [ray,F] using (projected_deriv w (normalWeight z d) (delta a) (delta b) 0 s).sub_const v
    · simpa [ray,F] using projected_deriv w (normalWeight z d) (delta a) (delta b) 1 s
    · simpa [ray,F] using projected_deriv w (normalWeight z d) (delta a) (delta b) 2 s
  rw [norm_sub_rev]
  exact JacobianTaylor.ray_bound ray r c0 c1 c2 c3 deriv
    (by simpa [ray,F,norm_sub_rev] using e0) (by simpa [ray,F] using e1)
    (by simpa [ray,F] using e2) (by intro s hs; simpa [ray,F] using e3 s hs) t ht

#print axioms ray_defect
run_cmd do
  for n in [``third_formula, ``third_bound, ``ray_defect] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticRayJacobian
