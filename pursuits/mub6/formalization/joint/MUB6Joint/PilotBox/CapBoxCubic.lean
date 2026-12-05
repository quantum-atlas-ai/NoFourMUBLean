import MUB6Joint.PilotBox.CapBoxQuadratic

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapBoxCubic
open CapBoxRange CapBoxTree
open scoped BigOperators

/-- The twenty distinct cubic monomials in four source coordinates. -/
def monomial : Fin 20 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),
    (1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)]

/-- Integer interval for a cubic monomial, with the exact square on repeated coordinates. -/
def mon_interval (box : Box) (j : Fin 20) : Range :=
  let (a,b,c) := monomial j
  if a = b then (box a).square.mul (box c)
  else if b = c then (box a).mul (box b).square
  else ((box a).mul (box b)).mul (box c)

/-- The three-factor interval contains the real monomial. -/
theorem mon_mem {box : Box} {x : Fin 4 → ℝ} (hit : inside box x) (j : Fin 20) :
    (mon_interval box j).Mem (x (monomial j).1 * x (monomial j).2.1 * x (monomial j).2.2) := by
  unfold mon_interval
  cases monomial j with
  | mk a pair =>
    rcases pair with ⟨b,c⟩
    change (if a = b then (box a).square.mul (box c)
      else if b = c then (box a).mul (box b).square
      else ((box a).mul (box b)).mul (box c)).Mem (x a * x b * x c)
    split_ifs with ab bc
    · subst b
      exact mul_mem (square_mem (hit a)) (hit c)
    · subst c
      simpa only [mul_assoc] using mul_mem (hit a) (square_mem (hit b))
    · exact mul_mem (mul_mem (hit a) (hit b)) (hit c)

/-- Evaluate the cubic in the same monomial order as the rational certificate. -/
def eval (coeff : Fin 4 → Fin 20 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ j, coeff i j * (x (monomial j).1 * x (monomial j).2.1 * x (monomial j).2.2)

/-- Interval for every target coordinate on an integer source box. -/
def output (coeff : Fin 4 → Fin 20 → Range) (box : Box) (i : Fin 4) : Range :=
  CapBoxQuadratic.sumRange fun j => (coeff i j).mul (mon_interval box j)

/-- Containment of the real cubic in its integer output box at the common scale. -/
theorem output_mem {bounds : Fin 4 → Fin 20 → Range} {coeff : Fin 4 → Fin 20 → ℝ}
    (entry : ∀ i j, (bounds i j).Mem (coeff i j))
    {box : Box} {x : Fin 4 → ℝ} (hit : inside box x) (i : Fin 4) :
    (output bounds box i).Mem (eval coeff x i) :=
  CapBoxQuadratic.sum_mem fun j => mul_mem (entry i j) (mon_mem hit j)

/-- The two exclusion checks use the source sphere and cap. The last check
uses the weighted cubic target norm on the entire current box. -/
def tests (scale : ℤ) (normal : Fin 4 → ℤ) (num den limit : ℤ)
    (coeff : Fin 4 → Fin 20 → Range) (i : Fin 3) (box : Box) : Bool :=
  if i = 0 then decide (scale*scale < (sphere box).lo ∨ (sphere box).hi < scale*scale)
  else if i = 1 then decide ((capRange normal box).hi * den < num * scale)
  else decide ((sphere (output coeff box)).hi ≤ limit)

/-- An accepted finite leaf bounds the true weighted cubic on the prescribed cap. -/
theorem leaf_sound (scale : ℤ) (normal : Fin 4 → ℤ) (num den limit : ℤ)
    (positive : 0 ≤ den) (bounds : Fin 4 → Fin 20 → Range) (coeff : Fin 4 → Fin 20 → ℝ)
    (entry : ∀ i j, (bounds i j).Mem (coeff i j)) {i : Fin 3} {box : Box} {x : Fin 4 → ℝ}
    (ok : tests scale normal num den limit bounds i box = true)
    (hit : inside box x) (unit : (∑ j, x j * x j) = (scale : ℝ)*(scale : ℝ))
    (side : (num : ℝ)*(scale : ℝ) ≤ (∑ j, (normal j : ℝ)*x j)*(den : ℝ)) :
    (∑ j, eval coeff x j * eval coeff x j) ≤ (limit : ℝ) := by
  by_cases isSphere : i = 0
  · have sep := of_decide_eq_true (by simpa only [tests, ite_eq_left isSphere] using ok :
        decide (scale*scale < (sphere box).lo ∨ (sphere box).hi < scale*scale) = true)
    have enclosed := sphere_mem hit
    rw [unit] at enclosed
    rcases sep with low | high
    · have bound : (scale : ℝ)*(scale : ℝ) < ((sphere box).lo : ℝ) := by exact_mod_cast low
      exact False.elim ((not_lt_of_ge enclosed.1) bound)
    · have bound : ((sphere box).hi : ℝ) < (scale : ℝ)*(scale : ℝ) := by exact_mod_cast high
      exact False.elim ((not_lt_of_ge enclosed.2) bound)
  · by_cases isCap : i = 1
    · have sep := of_decide_eq_true (by simpa only [tests, ite_eq_right isSphere, ite_eq_left isCap] using ok :
          decide ((capRange normal box).hi * den < num * scale) = true)
      have bound : ((capRange normal box).hi : ℝ)*(den : ℝ) < (num : ℝ)*(scale : ℝ) := by
        exact_mod_cast sep
      have den0 : (0 : ℝ) ≤ den := by exact_mod_cast positive
      exact False.elim ((not_lt_of_ge
        (side.trans (mul_le_mul_of_nonneg_right (cap_mem hit normal).2 den0))) bound)
    · have accept := of_decide_eq_true (by simpa only [tests, ite_eq_right isSphere, ite_eq_right isCap] using ok :
          decide ((sphere (output bounds box)).hi ≤ limit) = true)
      have bound : ((sphere (output bounds box)).hi : ℝ) ≤ (limit : ℝ) := by
        exact_mod_cast accept
      exact (sphere_mem (output_mem entry hit)).2.trans bound

/-- Replay the checked subdivision on the original cap and the actual cubic coefficients. -/
theorem checked_cap (scale : ℤ) (normal : Fin 4 → ℤ) (num den limit : ℤ)
    (positive : 0 ≤ den) (bounds : Fin 4 → Fin 20 → Range) (coeff : Fin 4 → Fin 20 → ℝ)
    (entry : ∀ i j, (bounds i j).Mem (coeff i j)) (box : Box) (tree : Tree)
    (ok : check (tests scale normal num den limit bounds) box tree = true) (x : Fin 4 → ℝ)
    (hit : inside box x) (unit : (∑ j, x j * x j) = (scale : ℝ)*(scale : ℝ))
    (side : (num : ℝ)*(scale : ℝ) ≤ (∑ j, (normal j : ℝ)*x j)*(den : ℝ)) :
    (∑ j, eval coeff x j * eval coeff x j) ≤ (limit : ℝ) :=
  sound (tests scale normal num den limit bounds) (fun y =>
    (∑ j, y j * y j) = (scale : ℝ)*(scale : ℝ) →
    (num : ℝ)*(scale : ℝ) ≤ (∑ j, (normal j : ℝ)*y j)*(den : ℝ) →
    (∑ j, eval coeff y j * eval coeff y j) ≤ (limit : ℝ))
    (fun _ _ _ pass mem => leaf_sound scale normal num den limit positive bounds coeff entry pass mem)
    tree box ok x hit unit side

end MUB6Joint.PilotBox.CapBoxCubic
