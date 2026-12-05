import MUB6Joint.PilotBox.CapBoxTree
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapBoxQuadratic
open CapBoxRange CapBoxTree
open scoped BigOperators

/-- The ten different quadratic monomials in four coordinates. -/
def monomial : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]

/-- Integer interval coefficients of the normalized quadratic predictor. -/
structure Fit where
  scale : ℤ
  constant : Fin 4 → Range
  linear : Fin 4 → Fin 4 → Range
  quadratic : Fin 4 → Fin 10 → Range

/-- Sum independently enclosed coordinates. -/
def sumRange {n : ℕ} (v : Fin n → Range) : Range :=
  ⟨∑ i, (v i).lo, ∑ i, (v i).hi⟩

/-- The sum of integer intervals contains the sum of enclosed real values. -/
theorem sum_mem {n : ℕ} {v : Fin n → Range} {x : Fin n → ℝ}
    (input : ∀ i, (v i).Mem (x i)) :
    (sumRange v).Mem (∑ i, x i) := by
  unfold sumRange Range.Mem
  simp only [Int.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (input i).1, Finset.sum_le_sum fun i _ => (input i).2⟩

/-- Evaluate one scaled monomial with an exact square enclosure on the diagonal. -/
def monRange (b : Box) (k : Fin 10) : Range :=
  let (i,j) := monomial k
  if i = j then (b i).square else (b i).mul (b j)

/-- The monomial test works on the full closed input box. -/
theorem mon_mem {b : Box} {x : Fin 4 → ℝ} (h : inside b x) (k : Fin 10) :
    (monRange b k).Mem (x (monomial k).1 * x (monomial k).2) := by
  unfold monRange
  cases monomial k with
  | mk i j =>
      change (if i = j then (b i).square else (b i).mul (b j)).Mem (x i * x j)
      split_ifs with hi
      · subst j
        exact square_mem (h i)
      · exact mul_mem (h i) (h j)

/-- Interval enclosure after rescaling all terms to the common cubic scale. -/
def output (f : Fit) (b : Box) (i : Fin 4) : Range :=
  (((f.constant i).mul (.point (f.scale*f.scale))).add
    (sumRange fun j => ((f.linear i j).mul (b j)).mul (.point f.scale))).add
    (sumRange fun k => (f.quadratic i k).mul (monRange b k))

/-- The real polynomial on coordinates already multiplied by the grid scale. -/
def eval (s : ℝ) (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ)
    (q : Fin 4 → Fin 10 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  c i * (s*s) + (∑ j, l i j * x j * s) +
    ∑ k, q i k * (x (monomial k).1 * x (monomial k).2)

/-- The finite computation encloses every coordinate of the exact polynomial. -/
theorem output_mem {f : Fit} {b : Box} {x c : Fin 4 → ℝ}
    {l : Fin 4 → Fin 4 → ℝ} {q : Fin 4 → Fin 10 → ℝ} (h : inside b x)
    (hc : ∀ i, (f.constant i).Mem (c i)) (hl : ∀ i j, (f.linear i j).Mem (l i j))
    (hq : ∀ i k, (f.quadratic i k).Mem (q i k)) (i : Fin 4) :
    (output f b i).Mem (eval f.scale c l q x i) := by
  unfold output eval
  have castpt : (Range.point (f.scale * f.scale)).Mem ((f.scale : ℝ)*(f.scale : ℝ)) := by
    simpa only [Int.cast_mul] using point_mem (f.scale*f.scale)
  exact add_mem (add_mem (mul_mem (hc i) castpt)
    (sum_mem fun j => mul_mem (mul_mem (hl i j) (h j)) (point_mem _)))
    (sum_mem fun k => mul_mem (hq i k) (mon_mem h k))

/-- Test a leaf by separation from the sphere, separation from the cap, or the output bound. -/
def tests (f : Fit) (v : Fin 4 → ℤ) (hn hd limit : ℤ)
    (i : Fin 3) (b : Box) : Bool :=
  if i = 0 then decide (f.scale*f.scale < (sphere b).lo ∨ (sphere b).hi < f.scale*f.scale)
  else if i = 1 then decide ((capRange v b).hi * hd < hn * f.scale)
  else decide ((sphere (output f b)).hi ≤ limit)

/-- Checked leaves bound the actual predictor on every point satisfying the scaled
original sphere and cap conditions. -/
theorem tests_sound (f : Fit) (v : Fin 4 → ℤ) (hn hd limit : ℤ) (positive : 0 ≤ hd)
    (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → Fin 10 → ℝ)
    (hc : ∀ i, (f.constant i).Mem (c i)) (hl : ∀ i j, (f.linear i j).Mem (l i j))
    (hq : ∀ i k, (f.quadratic i k).Mem (q i k)) {i : Fin 3} {b : Box}
    {x : Fin 4 → ℝ} (checked : tests f v hn hd limit i b = true) (mem : inside b x)
    (unit : (∑ j, x j * x j) = (f.scale : ℝ)*(f.scale : ℝ))
    (hit : (hn : ℝ)*(f.scale : ℝ) ≤ (∑ j, (v j : ℝ)*x j)*(hd : ℝ)) :
    (∑ j, eval f.scale c l q x j * eval f.scale c l q x j) ≤ (limit : ℝ) := by
  by_cases isSphere : i = 0
  · have sep := of_decide_eq_true (by simpa [tests, isSphere] using checked :
        decide (f.scale*f.scale < (sphere b).lo ∨ (sphere b).hi < f.scale*f.scale) = true)
    have bound := sphere_mem mem
    rw [unit] at bound
    rcases sep with low | high
    · have low' : (f.scale : ℝ)*(f.scale : ℝ) < ((sphere b).lo : ℝ) := by exact_mod_cast low
      exact False.elim ((not_lt_of_ge bound.1) low')
    · have high' : ((sphere b).hi : ℝ) < (f.scale : ℝ)*(f.scale : ℝ) := by exact_mod_cast high
      exact False.elim ((not_lt_of_ge bound.2) high')
  · by_cases isCap : i = 1
    · have sep := of_decide_eq_true (by simpa [tests, isSphere, isCap] using checked :
          decide ((capRange v b).hi * hd < hn * f.scale) = true)
      have sep' : ((capRange v b).hi : ℝ)*(hd : ℝ) < (hn : ℝ)*(f.scale : ℝ) := by exact_mod_cast sep
      have hd0 : 0 ≤ (hd : ℝ) := by exact_mod_cast positive
      exact False.elim ((not_lt_of_ge (hit.trans
        (mul_le_mul_of_nonneg_right (cap_mem mem v).2 hd0))) sep')
    · have out := of_decide_eq_true (by simpa [tests, isSphere, isCap] using checked :
          decide ((sphere (output f b)).hi ≤ limit) = true)
      have upper : ((sphere (output f b)).hi : ℝ) ≤ (limit : ℝ) := by exact_mod_cast out
      exact (sphere_mem (output_mem mem hc hl hq)).2.trans upper

/-- Use a finite integer subdivision to bound the full original cap. -/
theorem checked_cap (f : Fit) (v : Fin 4 → ℤ) (hn hd limit : ℤ)
    (positive : 0 ≤ hd) (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → Fin 10 → ℝ)
    (hc : ∀ i, (f.constant i).Mem (c i)) (hl : ∀ i j, (f.linear i j).Mem (l i j))
    (hq : ∀ i k, (f.quadratic i k).Mem (q i k)) (b : Box) (t : Tree)
    (ok : check (tests f v hn hd limit) b t = true) (x : Fin 4 → ℝ) (mem : inside b x)
    (unit : (∑ j, x j * x j) = (f.scale : ℝ)*(f.scale : ℝ))
    (hit : (hn : ℝ)*(f.scale : ℝ) ≤ (∑ j, (v j : ℝ)*x j)*(hd : ℝ)) :
    (∑ j, eval f.scale c l q x j * eval f.scale c l q x j) ≤ (limit : ℝ) :=
  sound (tests f v hn hd limit) (fun y =>
    (∑ j, y j * y j) = (f.scale : ℝ)*(f.scale : ℝ) →
    (hn : ℝ)*(f.scale : ℝ) ≤ (∑ j, (v j : ℝ)*y j)*(hd : ℝ) →
    (∑ j, eval f.scale c l q y j * eval f.scale c l q y j) ≤ (limit : ℝ))
    (fun _ _ _ test contained => tests_sound f v hn hd limit positive c l q hc hl hq test contained)
    t b ok x mem unit hit

#print axioms checked_cap
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_cap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapBoxQuadratic
