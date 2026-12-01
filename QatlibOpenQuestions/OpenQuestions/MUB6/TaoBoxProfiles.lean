module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoSymmetricBoxes
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

/-!
# Transport sorted Tao column profiles to original five-dimensional input boxes
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoBoxes

open TaoPhaseGrid TaoLinearEdge TaoQuadratic

noncomputable def middle (m d : ℕ) : ℝ := (2*(d:ℝ)+1)/(2*m)

theorem excluded_profile (c : QuadraticCell) (hm : 0 < c.level)
    (valid : c.linearCheck = true ∨ c.check = true) :
    Excluded (fun i => middle c.level (c.digits i)) (1/(2*(c.level : ℝ))) := by
  intro x hx
  let θ := fun i => 2*Real.pi*(middle c.level (c.digits i) + x i)
  have hl : (0:ℝ) < c.level := by exact_mod_cast hm
  have offsets (i : Fin 5) :
      |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level := by
    have eqn : θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level = (2*Real.pi)*x i := by
      dsimp [θ, middle]; field_simp; ring
    rw [eqn, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    calc
      _ ≤ (2*Real.pi) * (1/(2*(c.level : ℝ))) := mul_le_mul_of_nonneg_left (hx i) (by positivity)
      _ = Real.pi/c.level := by ring
  have angle (i : Fin 5) : rot (θ i) = phasor (middle c.level (c.digits i)+x i) := by
    unfold rot phasor
    congr 1
    exact mul_comm _ _
  simpa only [angle] using c.physical_either valid θ offsets

/-- A finite certificate for a column reduction. The input digits appear in the
published coordinate order, the row exponents are integers in the third roots
of unity, and all equalities below are integer equalities. -/
def Matches (m : ℕ) (b : Fin 5 → ℕ) (e : Fin 5 → ℤ) (d : Fin 5 → ℕ)
    (p : Fin 5 ≃ Fin 5) (negative : Bool) (w : Fin 5 → ℤ) : Prop :=
  ∀ i, 3*(2*(b (p i) : ℤ)+1) - 2*(m:ℤ)*e (p i) =
    (if negative then -1 else 1) * (3*(2*(d i : ℤ)+1)) + 6*(m:ℤ)*w i

/-- All continuous points in the original input bin inherit exclusion from a
sorted or conjugate representative. No quadrature tolerance enters the match. -/
theorem original_of_matches (c : QuadraticCell) (hm : 0 < c.level)
    (valid : c.linearCheck = true ∨ c.check = true) (b : Fin 5 → ℕ) (e : Fin 5 → ℤ)
    (perm : Fin 5 ≃ Fin 5) (negative : Bool) (winding : Fin 5 → ℤ)
    (matchEq : Matches c.level b e c.digits perm negative winding) :
    Excluded (fun i => middle c.level (b i) - (e i : ℝ)/3) (1/(2*(c.level : ℝ))) := by
  have hl : (c.level : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have base := excluded_profile c hm valid
  cases negative
  · apply reindex _ _ _ perm winding _ base
    intro i
    have hj := matchEq i
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hj
    have casted := congrArg (Int.cast : ℤ → ℝ) hj
    push_cast at casted
    dsimp [middle]
    field_simp
    linarith only [casted]
  · apply reindex _ _ _ perm winding _ (conjugate _ _ base)
    intro i
    have hj := matchEq i
    simp only [↓reduceIte, neg_one_mul] at hj
    have casted := congrArg (Int.cast : ℤ → ℝ) hj
    push_cast at casted
    dsimp [middle]
    field_simp
    linarith only [casted]

run_cmd
  for ax in (← Lean.collectAxioms ``original_of_matches) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the transport of a Tao box profile: {ax}"

end QatlibOpenQuestions.MUB6.TaoBoxes
