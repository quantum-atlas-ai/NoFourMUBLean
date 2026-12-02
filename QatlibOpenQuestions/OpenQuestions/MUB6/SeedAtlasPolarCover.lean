module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spherical cap coverage from directed neighbors of finitely many polar vertices
oq_supports: mub6

Only incidence, the opposite directed slack and an upper bound on the squared
length of each vertex are needed. No completeness assertion about an external
convex hull computation is assumed.
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar

open Matrix
open scoped Matrix

/-- A list of candidate polar vertices bounds the whole polar if each vertex has four
active planes and four neighbors that preserve three planes and release the fourth. -/
theorem hits_of_directed_neighbors {V C : Type*} [Fintype V] [Nonempty V]
    (p : V → Fin 4 → ℝ) (a : C → Fin 4 → ℝ) (b : C → ℝ)
    (active : V → Fin 4 → C) (next : V → Fin 4 → V)
    (inc : ∀ s i, a (active s i) ⬝ᵥ p s = b (active s i))
    (release : ∀ s i, a (active s i) ⬝ᵥ p (next s i) < b (active s i))
    (keep : ∀ s i j, i ≠ j → a (active s i) ⬝ᵥ p (next s j) = b (active s i))
    (x : Fin 4 → ℝ) (short : ∀ s, p s ⬝ᵥ p s < x ⬝ᵥ x) :
    ∃ c, b c ≤ a c ⬝ᵥ x := by
  classical
  by_contra! avoid
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun u => x ⬝ᵥ p u)
    Finset.univ_nonempty
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => a (active s i)
  let slack := fun j => b (active s j) - a (active s j) ⬝ᵥ p (next s j)
  have pos j : 0 < slack j := sub_pos.mpr (release s j)
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => (p s k - p (next s j) k) / slack j
  have col (v : Fin 4 → ℝ) (j : Fin 4) :
      (v ᵥ* D) j = (v ⬝ᵥ p s - v ⬝ᵥ p (next s j)) / slack j := by
    simp [vecMul, D, dotProduct, Fin.sum_univ_succ]
    ring
  have had : A * D = 1 := by
    ext i j
    change (a (active s i) ᵥ* D) j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [col, inc]
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.one_apply_eq] using div_self (pos i).ne'
    · simp [Matrix.one_apply_ne hij, keep s i j hij]
  have hda : D * A = 1 := mul_eq_one_comm.mp had
  have dpos (j : Fin 4) : 0 ≤ (x ᵥ* D) j := by
    rw [col]
    exact div_nonneg (sub_nonneg.mpr (hs _ (Finset.mem_univ _))) (pos j).le
  have aneg (j : Fin 4) : (A *ᵥ (x - p s)) j ≤ 0 := by
    change a (active s j) ⬝ᵥ (x - p s) ≤ _
    rw [dotProduct_sub, inc]
    exact sub_nonpos.mpr (avoid (active s j)).le
  have le : x ⬝ᵥ (x - p s) ≤ 0 := by
    calc
      _ = (x ᵥ* D) ⬝ᵥ (A *ᵥ (x - p s)) := by
        rw [← dotProduct_mulVec, mulVec_mulVec, hda, one_mulVec]
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (dpos j) (aneg j)
  have nn : 0 ≤ (x - p s) ⬝ᵥ (x - p s) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [dotProduct_sub] at le
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (p s) x] at nn
  linarith [short s]

/-- An exact homogeneous point of the polar in four coordinates. -/
structure Point where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  den : ℕ

/-- The numerator coordinates of a polar point. -/
def Point.num (p : Point) : Fin 4 → ℤ := ![p.a, p.b, p.c, p.d]

/-- The Euclidean point represented by the homogeneous data. -/
noncomputable def Point.realPoint (p : Point) (i : Fin 4) : ℝ := (p.num i : ℝ) / p.den

/-- Multiply a cap's normal by its positive height denominator. -/
noncomputable def normal (c : Cap) : Fin 4 → ℝ :=
  ![(c.den : ℝ) * c.a, (c.den : ℝ) * c.b, (c.den : ℝ) * c.c, (c.den : ℝ) * c.d]

/-- Unnormalized integer pairing between a cap plane and a point. -/
def pairing (c : Cap) (p : Point) : ℤ :=
  (c.den : ℤ) * (c.a * p.a + c.b * p.b + c.c * p.c + c.d * p.d)

/-- The point has positive denominator and strictly subunit Euclidean norm. -/
def shortPoint (p : Point) : Bool := decide
  (0 < p.den ∧ p.a ^ 2 + p.b ^ 2 + p.c ^ 2 + p.d ^ 2 < (p.den : ℤ) ^ 2)

/-- The point lies on this cap plane, in homogeneous integer coordinates. -/
def onPlane (c : Cap) (p : Point) : Bool := decide (pairing c p = c.num * p.den)

/-- This point strictly releases the given cap plane. -/
def belowPlane (c : Cap) (p : Point) : Bool := decide (pairing c p < c.num * p.den)

private theorem plane_formula (c : Cap) (p : Point) :
    normal c ⬝ᵥ p.realPoint = (pairing c p : ℝ) / p.den := by
  simp [normal, Point.realPoint, Point.num, pairing, dotProduct, Fin.sum_univ_succ]
  ring

private theorem length_formula (p : Point) :
    p.realPoint ⬝ᵥ p.realPoint =
      ((p.a ^ 2 + p.b ^ 2 + p.c ^ 2 + p.d ^ 2 : ℤ) : ℝ) / (p.den : ℝ) ^ 2 := by
  simp [Point.realPoint, Point.num, dotProduct, Fin.sum_univ_succ]
  ring

/-- Finite, purely integer checks imply continuous coverage by the original caps, at any radius. -/
theorem hits_of_integer_neighbors {V C : Type*} [Fintype V] [Nonempty V]
    (point : V → Point) (cap : C → Cap) (active : V → Fin 4 → C) (next : V → Fin 4 → V)
    (short : ∀ s, shortPoint (point s) = true)
    (inc : ∀ s i, onPlane (cap (active s i)) (point s) = true)
    (release : ∀ s i, belowPlane (cap (active s i)) (point (next s i)) = true)
    (keep : ∀ s i j, i ≠ j → onPlane (cap (active s i)) (point (next s j)) = true)
    {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ i, w i ^ 2) = r) : ∃ j, (cap j).Hits r w := by
  have hpos (s) : (0 : ℝ) < (point s).den := by
    have h := short s
    simp only [shortPoint, decide_eq_true_eq] at h
    exact_mod_cast h.1
  have eqp (s) (i : C) (h : onPlane (cap i) (point s) = true) :
      normal (cap i) ⬝ᵥ (point s).realPoint = (cap i).num := by
    rw [plane_formula, div_eq_iff (hpos s).ne']
    simp only [onPlane, decide_eq_true_eq] at h
    exact_mod_cast h
  have lep (s) (i : C) (h : belowPlane (cap i) (point s) = true) :
      normal (cap i) ⬝ᵥ (point s).realPoint < (cap i).num := by
    rw [plane_formula, div_lt_iff₀ (hpos s)]
    simp only [belowPlane, decide_eq_true_eq] at h
    exact_mod_cast h
  let x := fun i => w i / r
  have hn : x ⬝ᵥ x = 1 := by
    have hw2 : ∑ i, w i ^ 2 = r ^ 2 := by
      rw [← hw, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc
      _ = (∑ i, w i ^ 2) / r ^ 2 := by
        simp [dotProduct, x, Fin.sum_univ_succ]
        ring
      _ = 1 := by rw [hw2, div_self (pow_ne_zero _ hr.ne')]
  obtain ⟨j, hj⟩ := hits_of_directed_neighbors (fun s => (point s).realPoint)
    (fun j => normal (cap j)) (fun j => ((cap j).num : ℝ)) active next
    (fun s i => eqp _ _ (inc s i)) (fun s i => lep _ _ (release s i))
    (fun s i j h => eqp _ _ (keep s i j h)) x (fun s => by
      rw [hn, length_formula, div_lt_one (sq_pos_of_pos (hpos s))]
      have h := short s
      simp only [shortPoint, decide_eq_true_eq] at h
      exact_mod_cast h.2)
  refine ⟨j, ?_⟩
  have hdot : normal (cap j) ⬝ᵥ x =
      ((cap j).den : ℝ) * ((cap j).a * w 0 + (cap j).b * w 1 + (cap j).c * w 2 + (cap j).d * w 3) / r := by
    simp [normal, dotProduct, Fin.sum_univ_succ, x]
    ring
  rw [hdot] at hj
  exact (le_div_iff₀ hr).mp hj

/-- The indices stored at a polar vertex. A neighbor for each opposite plane suffices. -/
structure Vertex (n m : ℕ) where
  point : Point
  active : Fin 4 → Fin m
  next : Fin 4 → Fin n

/-- Integer checks of one vertex; unchanged planes are checked by exact index matching. -/
def rowTest {n m : ℕ} (caps : Fin m → Cap) (entry : Fin n → Vertex n m) (s : Fin n) : Bool :=
  decide (shortPoint (entry s).point = true ∧
    (∀ i, onPlane (caps ((entry s).active i)) (entry s).point = true) ∧
    (∀ i, belowPlane (caps ((entry s).active i)) (entry ((entry s).next i)).point = true) ∧
    (∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, (entry ((entry s).next j)).active k = (entry s).active i))

/-- Bounded natural-number indexing allows interval shards, including unequal final widths. -/
def rowNatTest {n m : ℕ} (caps : Fin m → Cap) (entry : Fin n → Vertex n m) (i : ℕ) : Bool :=
  if hi : i < n then rowTest caps entry ⟨i, hi⟩ else false

/-- Every index in this half-open window satisfies the same Boolean predicate. -/
abbrev PassesWindow (f : ℕ → Bool) (start width : ℕ) : Prop :=
  ∀ i : Fin width, f (start + i.val) = true

/-- Join certified consecutive windows without re-evaluating their contents. -/
theorem PassesWindow.join {f : ℕ → Bool} {start a b : ℕ} (hl : PassesWindow f start a)
    (hr : PassesWindow f (start+a) b) : PassesWindow f start (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact hl ⟨i.val, h⟩
  · let j : Fin b := ⟨i.val-a, by have := i.isLt; omega⟩
    have he : start+i.val = start+a+j.val := by dsimp [j]; omega
    rw [he]
    exact hr j

/-- A complete window supplies a real boundary cover; row adjacency transports the three retained planes. -/
theorem hits_of_window {n m : ℕ} [NeZero n] (caps : Fin m → Cap) (entry : Fin n → Vertex n m)
    (window : PassesWindow (rowNatTest caps entry) 0 n) {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : Real.sqrt (∑ i, w i ^ 2) = r) : ∃ j, (caps j).Hits r w := by
  have row (s : Fin n) : rowTest caps entry s = true := by
    simpa [rowNatTest, s.isLt] using window s
  simp only [rowTest, decide_eq_true_eq] at row
  apply hits_of_integer_neighbors (fun s => (entry s).point) caps
    (fun s => (entry s).active) (fun s => (entry s).next)
    (fun s => (row s).1) (fun s => (row s).2.1) (fun s => (row s).2.2.1) _ hr hw
  intro s i j hij
  obtain ⟨k, hk⟩ := (row s).2.2.2 i j hij
  rw [← hk]
  exact (row _).2.1 k

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar
