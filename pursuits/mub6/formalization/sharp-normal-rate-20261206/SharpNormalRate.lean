module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Polynomial Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpNormalRate

noncomputable def parameterMajorant (c a l : ℝ) : Fin 4 → ℝ[X] := ![
  C c*X+C (a/2)*X^2+C (l/6)*X^3,
  C c+C a*X+C (l/2)*X^2,
  C a+C l*X,C l]

theorem parameter_derivative (c a l t : ℝ) (i : Fin 3) :
    ((parameterMajorant c a l i.castSucc).derivative).eval t =
      (parameterMajorant c a l i.succ).eval t := by
  fin_cases i <;> simp [parameterMajorant,Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

/-- First, second and uniform third derivatives of the parameter path;
the operator-valued difference starts at zero. -/
theorem parameter_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 4 → ℝ → E) (r c a l : ℝ)
    (deriv : ∀ (i : Fin 3) t, t∈Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (h0 : f 0 0=0) (h1 : ‖f 1 0‖≤c) (h2 : ‖f 2 0‖≤a)
    (h3 : ∀ t∈Icc 0 r, ‖f 3 t‖≤l) :
    ∀ t∈Icc 0 r, ‖f 0 t‖≤c*t+a*t^2/2+l*t^3/6 := by
  let bound (i : Fin 4) (t : ℝ) := (parameterMajorant c a l i).eval t
  have atzero (i : Fin 3) : ‖f i.castSucc 0‖≤bound i.castSucc 0 := by
    fin_cases i <;> simp [bound,parameterMajorant,h0,h1,h2]
  have step (i : Fin 3) (higher : ∀ t∈Icc 0 r, ‖f i.succ t‖≤bound i.succ t) :
      ∀ t∈Icc 0 r, ‖f i.castSucc t‖≤bound i.castSucc t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht => (deriv i t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv i t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (atzero i)
      (parameterMajorant c a l i.castSucc).continuous.continuousOn ?_
      (fun t ht => higher t ⟨ht.1,ht.2.le⟩)
    intro t _
    have hp := (parameterMajorant c a l i.castSucc).hasDerivAt t
    rw [parameter_derivative] at hp
    exact hp.hasDerivWithinAt
  have last (t : ℝ) (ht : t∈Icc 0 r) : ‖f 3 t‖≤bound 3 t := by
    simpa [bound,parameterMajorant] using h3 t ht
  intro t ht
  have whole := step 0 (step 1 (step 2 last)) t ht
  have value : bound 0 t = c*t+a*t^2/2+l*t^3/6 := by
    change ((C c*X+C (a/2)*X^2+C (l/6)*X^3 : ℝ[X]).eval t)=_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    ring
  rw [←value]
  exact whole

noncomputable def normalMajorant (d l : ℝ) : Fin 3 → ℝ[X] := ![
  C d*X+C (l/2)*X^2,C d+C l*X,C l]

theorem normal_derivative (d l t : ℝ) (i : Fin 2) :
    ((normalMajorant d l i.castSucc).derivative).eval t =
      (normalMajorant d l i.succ).eval t := by
  fin_cases i
  · simp [normalMajorant,Polynomial.derivative_mul,Polynomial.derivative_pow]
    ring
  · simp [normalMajorant,Polynomial.derivative_mul]

/-- The subsequent normal-coordinate path uses its own second derivative;
no first-order output bound is reused as a second-order one. -/
theorem normal_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 3 → ℝ → E) (r d l : ℝ)
    (deriv : ∀ (i : Fin 2) t, t∈Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (h0 : f 0 0=0) (h1 : ‖f 1 0‖≤d)
    (h2 : ∀ t∈Icc 0 r, ‖f 2 t‖≤l) :
    ∀ t∈Icc 0 r, ‖f 0 t‖≤d*t+l*t^2/2 := by
  let bound (i : Fin 3) (t : ℝ) := (normalMajorant d l i).eval t
  have atzero (i : Fin 2) : ‖f i.castSucc 0‖≤bound i.castSucc 0 := by
    fin_cases i <;> simp [bound,normalMajorant,h0,h1]
  have step (i : Fin 2) (higher : ∀ t∈Icc 0 r, ‖f i.succ t‖≤bound i.succ t) :
      ∀ t∈Icc 0 r, ‖f i.castSucc t‖≤bound i.castSucc t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht => (deriv i t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv i t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (atzero i)
      (normalMajorant d l i.castSucc).continuous.continuousOn ?_
      (fun t ht => higher t ⟨ht.1,ht.2.le⟩)
    intro t _
    have hp := (normalMajorant d l i.castSucc).hasDerivAt t
    rw [normal_derivative] at hp
    exact hp.hasDerivWithinAt
  have last (t : ℝ) (ht : t∈Icc 0 r) : ‖f 2 t‖≤bound 2 t := by
    simpa [bound,normalMajorant] using h2 t ht
  intro t ht
  have whole := step 0 (step 1 last) t ht
  have value : bound 0 t = d*t+l*t^2/2 := by
    change ((C d*X+C (l/2)*X^2 : ℝ[X]).eval t)=_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    ring
  rw [←value]
  exact whole

/-- The exact scalar majorant used in the original normal-Jacobian certificate.
The endpoint decomposition into the actual two paths must be supplied by the
physical derivative producer. This lemma proves no such path by assumption. -/
theorem sharp_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 4 → ℝ → E) (g : Fin 3 → ℝ → E)
    (r τ c a l d L x base : ℝ) (hr : 0≤r) (ht : 0≤τ)
    (df : ∀ (i : Fin 3) t, t∈Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (dg : ∀ (i : Fin 2) t, t∈Icc 0 τ → HasDerivAt (g i.castSucc) (g i.succ t) t)
    (f0 : f 0 0=0) (f1 : ‖f 1 0‖≤c) (f2 : ‖f 2 0‖≤a)
    (f3 : ∀ t∈Icc 0 r, ‖f 3 t‖≤l)
    (g0 : g 0 0=0) (g1 : ‖g 1 0‖≤d+L*x^2*base)
    (g2 : ∀ t∈Icc 0 τ, ‖g 2 t‖≤L*x^3) :
    ‖f 0 r+g 0 τ‖≤c*r+a*r^2/2+l*r^3/6+(d+L*x^2*base)*τ+L*x^3*τ^2/2 := by
  have hf := parameter_bound f r c a l df f0 f1 f2 f3 r ⟨hr,le_rfl⟩
  have hg := normal_bound g τ (d+L*x^2*base) (L*x^3) dg g0 g1 g2 τ ⟨ht,le_rfl⟩
  have h := (norm_add_le (f 0 r) (g 0 τ)).trans (add_le_add hf hg)
  linarith only [h]

#print axioms sharp_split
run_cmd do
  for d in [``parameter_bound,``normal_bound,``sharp_split] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpNormalRate
