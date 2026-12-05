module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse
import Lean.Util.CollectAxioms

/-! Source-coordinate residuals about the tangent space of the Fourier matrix.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierTube
open FourierSeedReuse

/-- Coefficients of one affine approximation in the fixed Fourier tangent frame and its error budgets. -/
structure Fit where
  base : Fin 4 → ℚ
  slope : Fin 4 → Fin 4 → ℚ
  baseError : ℚ
  slopeError : Fin 4 → ℚ

/-- Each integral generator of the original SC175 frame divided by six, in ordinary six-place order. -/
def axis (k : Fin 4) (i j : Fin 6) : ℚ :=
  let sg : Fin 6 → ℚ := ![1,-1,1,-1,1,-1]
  let al : Fin 6 → ℚ := ![1,-2,1,1,-2,1]
  let be : Fin 6 → ℚ := ![1,1,-2,1,1,-2]
  (![sg i*al j,sg i*be j,al i*sg j,be i*sg j] k)/6

/-- A Fourier tangent in the row and column order of the original seed. -/
def linear (s : Witness) (v : Fin 4 → ℚ) (i j : Fin 6) : ℚ :=
  ∑ k, v k * axis k (s.rows i) (s.cols j)

/-- The original period lift with the fitted tangent subtracted from its center. -/
def residual (s : Witness) (f : Fit) : Witness :=
  { s with phases := fun i j => s.phases i j - linear s f.base i j,
           radius := 0, normal := 7/40 - f.baseError }

/-- Each entry of a tangent residual after removal of the two scalar phase gauges. -/
def slopeGap (s : Witness) (f : Fit) (k : Fin 4) : Square ℚ :=
  centered (fun i j => (s.frame.u i j k : ℚ)/s.frame.den - linear s (f.slope k) i j)

/-- The rational budget for all four fitted coordinates and the original normal deviation. -/
def total (s : Witness) (f : Fit) : ℚ := f.baseError + s.radius*(∑ k, f.slopeError k) + s.normal

/-- Bounds on the original gauge-projected center, four projected directions, and the whole affine normal budget. -/
def checks (s : Witness) (f : Fit) : Bool :=
  (residual s f).check && decide (0 ≤ f.baseError ∧
    (∀ k, 0 ≤ f.slopeError k ∧ (∑ x : Index, (slopeGap s f k x.1 x.2)^2) ≤ (f.slopeError k)^2) ∧
    total s f ≤ 1/50)

/-- The true phase center has the certified error even with the irrational value of π. -/
theorem center_sq (s : Witness) (f : Fit) (ok : checks s f = true) :
    ∑ x : Index, (centered (residual s f).offset x.1 x.2)^2 ≤ (f.baseError : ℝ)^2 := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := center_bound (residual s f) ok.1
  have b : (residual s f).budget = f.baseError := by simp [residual,Witness.budget]
  rwa [b] at h

/-- All four physical tangent residuals satisfy the individual outward bounds. -/
theorem slope_sq (s : Witness) (f : Fit) (ok : checks s f = true) (k : Fin 4) :
    (∑ x : Index, ((slopeGap s f k x.1 x.2 : ℚ) : ℝ)^2) ≤ (f.slopeError k : ℝ)^2 := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact_mod_cast (ok.2.2.1 k).2

#print axioms center_sq
#print axioms slope_sq
run_cmd do
  for d in #[``center_sq,``slope_sq] do
    for a in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube
