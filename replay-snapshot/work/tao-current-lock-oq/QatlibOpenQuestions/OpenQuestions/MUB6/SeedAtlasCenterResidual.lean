module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterAngles
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterPilot
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedSideContraction

/-!
# The true trigonometric residual in the original seed-zero center intervals
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Trig

open QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedSide

abbrev AngleTable := Fin 3 → Fin 3 → Checked

def angleQ {n : ℕ} (coeff : Fin n → ℤ) (p : Fin n → ℚ) : ℚ :=
  ∑ j, (coeff j : ℚ) * p j

theorem angleRow_eq {n : ℕ} (a : Fin n → ℤ) (p : Fin n → ℚ) :
    angleRow a (fun j => (p j : ℝ)) = (angleQ a p : ℝ) := by
  simp [angleRow,angleQ,smul_eq_mul]

def partQ (i : Fin 6) (w : Checked) : ℚ :=
  if i.val<3 then w.val.endpoint.C D else w.val.endpoint.S D

def rowId (i : Fin 6) : Fin 3 := ⟨i.val%3, Nat.mod_lt _ (by decide)⟩

def rowQ (i : Fin 6) (s t : AngleTable) : ℚ :=
  ∑ k, (partQ i (s (rowId i) k) + partQ i (t (rowId i) k))

def anglesMatch {n : ℕ} (s : AngleTable) (coeff : Fin 3 → Fin 3 → Fin n → ℤ)
    (p : Fin n → ℚ) : Bool := decide (∀ r k, (s r k).val.angle = angleQ (coeff r k) p)

def fitsResidual (c : Side) (s t : AngleTable) : Bool := decide
  (0 < c.df ∧ ∀ i, ((c.f i).lo : ℚ) ≤ (c.df:ℚ)*(rowQ i s t-6*error) ∧
    (c.df:ℚ)*(rowQ i s t+6*error) ≤ ((c.f i).hi : ℚ))

private theorem part_mem (i : Fin 6) (w : Checked) :
    let f := if i.val < 3 then Real.cos else Real.sin
    (partQ i w : ℝ) - (error : ℝ) ≤ f (w.val.angle : ℝ) ∧
      f (w.val.angle : ℝ) ≤ (partQ i w : ℝ) + (error : ℝ) := by
  have h := w.val.sound w.property
  by_cases h3 : i.val < 3
  · obtain ⟨l,r⟩ := abs_le.mp h.1
    simp [partQ,h3]; constructor <;> linarith
  · obtain ⟨l,r⟩ := abs_le.mp h.2
    simp [partQ,h3]; constructor <;> linarith

/-- Transfer interval row sums to the genuine six trigonometric equations evaluated
at the exact rational center using the exact side and seed coefficient tables. -/
theorem residual_contains (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (s t : AngleTable)
    (hs : anglesMatch s sideExponents p = true) (ht : anglesMatch t seedExponents θ = true)
    (hf : fitsResidual c s t = true) :
    ∀ i, (c.f i).Contains (c.df * equations (fun j => (θ j : ℝ)) (fun j => (p j : ℝ)) i) := by
  simp only [anglesMatch,decide_eq_true_eq] at hs ht
  simp only [fitsResidual,decide_eq_true_eq] at hf
  intro i
  let f := if i.val<3 then Real.cos else Real.sin
  let a (k : Fin 3) : ℝ := f ((s (rowId i) k).val.angle:ℝ) + f ((t (rowId i) k).val.angle:ℝ)
  let b (k : Fin 3) : ℝ := (partQ i (s (rowId i) k):ℝ) + (partQ i (t (rowId i) k):ℝ)
  have eq : equations (fun j => (θ j:ℝ)) (fun j => (p j:ℝ)) i = ∑ k, a k := by
    unfold equations; apply Finset.sum_congr rfl; intro k _
    simp only [a,hs,ht,angleRow_eq]; rfl
  have num : (rowQ i s t : ℝ) = ∑ k, b k := by simp [rowQ,b]
  have lo (k) : b k - (2:ℝ)*error ≤ a k := by
    have h := (part_mem i (s (rowId i) k)).1
    have g := (part_mem i (t (rowId i) k)).1
    dsimp only [b,a,f]; linarith only [h,g]
  have hi (k) : a k ≤ b k + (2:ℝ)*error := by
    have h := (part_mem i (s (rowId i) k)).2
    have g := (part_mem i (t (rowId i) k)).2
    dsimp only [b,a,f]; linarith only [h,g]
  have lsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => lo k
  have usum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hi k
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at lsum usum
  norm_num1 at lsum usum
  have hp : (0:ℝ)≤c.df := by exact_mod_cast hf.1.le
  obtain ⟨l,u⟩ := hf.2 i
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  push_cast at l' u'
  rw [num] at l' u'
  rw [eq]
  exact ⟨l'.trans (mul_le_mul_of_nonneg_left (by linarith only [lsum]) hp),
    (mul_le_mul_of_nonneg_left (by linarith only [usum]) hp).trans u'⟩

namespace Seed0

open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The original horizontal residual at the recorded 6-phase center. -/
theorem horizontal_residual : ∀ i, (horizontal.f i).Contains (horizontal.df *
    equations (fun j => (horizontalTheta j : ℝ)) (fun j => (horizontalCenter j : ℝ)) i) :=
  residual_contains _ _ _ horizontalSide horizontalSeed (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The original vertical residual at its own recorded center and transposed seed block. -/
theorem vertical_residual : ∀ i, (vertical.f i).Contains (vertical.df *
    equations (fun j => (verticalTheta j : ℝ)) (fun j => (verticalCenter j : ℝ)) i) :=
  residual_contains _ _ _ verticalSide verticalSeed (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Seed0
end QatlibOpenQuestions.MUB6.SeedAtlas.Trig
