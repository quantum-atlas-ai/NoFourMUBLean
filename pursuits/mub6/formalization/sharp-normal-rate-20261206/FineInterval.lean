import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasComplexBox
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Orientation.FineInterval

theorem add_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a+b).Mem (x+y) := by
  change |x+y-((a.m+b.m:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  push_cast
  rw [show x+y-((a.m:ℝ)+b.m) = (x-a.m)+(y-b.m) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

theorem sub_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a-b).Mem (x-y) := by
  change |x-y-((a.m-b.m:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  push_cast
  rw [show x-y-((a.m:ℝ)-b.m) = (x-a.m)-(y-b.m) by ring]
  exact (abs_sub ..).trans (add_le_add hx hy)

theorem neg_mem {a : RBall} {x : ℝ} (h : a.Mem x) : (-a).Mem (-x) := by
  change |-x-((-a.m:ℚ):ℝ)| ≤ (a.r:ℝ)
  change |x-(a.m:ℝ)|≤(a.r:ℝ) at h
  simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm] using h

theorem mul_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a*b).Mem (x*y) := by
  change |x*y-((a.m*b.m:ℚ):ℝ)| ≤ ((|a.m| * b.r + |b.m| * a.r + a.r*b.r:ℚ):ℝ)
  push_cast
  have hr : 0 ≤ (a.r:ℝ) := (abs_nonneg _).trans hx
  let u := x-(a.m:ℝ)
  let v := y-(b.m:ℝ)
  have e : x*y-(a.m:ℝ)*b.m = (a.m:ℝ)*v+(b.m:ℝ)*u+u*v := by dsimp [u,v]; ring
  rw [e]
  calc |(a.m:ℝ)*v+(b.m:ℝ)*u+u*v| ≤ |(a.m:ℝ)*v+(b.m:ℝ)*u|+|u*v| := abs_add_le ..
       _ ≤ |(a.m:ℝ)*v| + |(b.m:ℝ)*u| + |u*v| := by grw [abs_add_le]
       _ ≤ _ := by
         simp only [abs_mul]
         exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
           (mul_le_mul_of_nonneg_left hx (abs_nonneg _))) (mul_le_mul hx hy (abs_nonneg _) hr)

def scalar (q : ℚ) : RBall := ⟨q,0⟩
theorem scalar_mem (q : ℚ) : (scalar q).Mem (q:ℝ) := by simp [scalar,RBall.Mem]

def sumBox {α : Type*} [Fintype α] (b : α → RBall) : RBall :=
  ⟨∑ j, (b j).m, ∑ j, (b j).r⟩

theorem sum_mem {α : Type*} [Fintype α] (b : α → RBall) (x : α → ℝ)
    (h : ∀ j, (b j).Mem (x j)) : (sumBox b).Mem (∑ j, x j) := by
  change |(∑ j,x j)-((∑ j,(b j).m:ℚ):ℝ)|≤((∑ j,(b j).r:ℚ):ℝ)
  rw [Rat.cast_sum,Rat.cast_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)

theorem near {b : RBall} {x : ℝ} {q e : ℚ} (hx : b.Mem x)
    (h : |b.m-q|+b.r≤e) : |x-(q:ℝ)|≤(e:ℝ) := by
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  have ht : |x-(q:ℝ)|≤|x-(b.m:ℝ)|+|(b.m:ℝ)-(q:ℝ)| := abs_sub_le _ _ _
  change |x-(b.m:ℝ)| ≤ (b.r:ℝ) at hx
  linarith only [hx,hr,ht]

theorem magnitude_entry {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j|≤FirstTangent.magnitude A := by
  classical
  have inner : (A i j)^2 ≤ ∑ p, (A p j)^2 :=
    Finset.single_le_sum (fun p _ => sq_nonneg (A p j)) (Finset.mem_univ i)
  have outer : (∑ p, (A p j)^2) ≤ ∑ k, ∑ p, (A p k)^2 :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun p _ => sq_nonneg (A p k))
      (Finset.mem_univ j)
  change |A i j|≤Real.sqrt (∑ k,∑ p,(A p k)^2)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun p _ => sq_nonneg (A p k))]
  exact inner.trans outer

#print axioms sum_mem
run_cmd do
  for decl in [``sum_mem,``near,``magnitude_entry,``mul_mem] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Orientation.FineInterval
