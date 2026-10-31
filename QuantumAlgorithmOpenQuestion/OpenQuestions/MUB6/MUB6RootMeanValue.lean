import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.RationalBoxCover.RationalBoxCover
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Root-preserving mean-value semantics; no inverse or contraction assumption. -/
namespace QuantumAlgorithm.MUB6Root
open scoped BigOperators Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def line {n : ℕ} (m x : Vec n) (t : ℝ) : Vec n := fun i => m i + t * (x i-m i)
@[simp] theorem line_zero {n : ℕ} (m x : Vec n) : line m x 0 = m := by
  funext i; simp [line]
@[simp] theorem line_one {n : ℕ} (m x : Vec n) : line m x 1 = x := by
  funext i; simp [line]

def AlongDerivative {n : ℕ} (F : Vec n → Vec n) (J : Vec n → Mat n) : Prop :=
  ∀ m x t i, HasDerivAt (fun s => F (line m x s) i)
    (∑ j, J (line m x t) i j * (x j-m j)) t

theorem line_mem {n : ℕ} (b : Box (Fin n)) (m x : Vec n)
    (hm : b.Contains m) (hx : b.Contains x) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    b.Contains (line m x t) := by
  intro i
  have hmi := hm i; have hxi := hx i
  constructor <;> dsimp [line] <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hxi.1),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hmi.1),
    mul_nonneg ht.1 (sub_nonneg.mpr hxi.2),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hmi.2)]

/-- Each row may use a different segment point, still inside the same Jacobian bounds. -/
theorem exists_secant {n : ℕ} (F : Vec n → Vec n) (J : Vec n → Mat n)
    (hd : AlongDerivative F J) (b : Box (Fin n)) (m x : Vec n)
    (hm : b.Contains m) (hx : b.Contains x) (C D : Mat n)
    (hJ : ∀ y, b.Contains y → ∀ i j, |J y i j-C i j| ≤ D i j) :
    ∃ A : Mat n, F x-F m = A *ᵥ (x-m) ∧ ∀ i j, |A i j-C i j| ≤ D i j := by
  have hrow (i : Fin n) : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ j, J (line m x t) i j * (x j-m j)) = F x i-F m i := by
    have hc : ContinuousOn (fun t => F (line m x t) i) (Set.Icc 0 1) :=
      fun t _ => (hd m x t i).continuousAt.continuousWithinAt
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
      (fun t => F (line m x t) i)
      (fun t => ∑ j, J (line m x t) i j * (x j-m j)) (by norm_num : (0 : ℝ)<1)
      hc (fun t _ => hd m x t i)
    exact ⟨t,ht,by simpa using he⟩
  choose t ht he using hrow
  refine ⟨fun i j => J (line m x (t i)) i j,?_,?_⟩
  · funext i
    exact (he i).symm
  · intro i j
    exact hJ _ (line_mem b m x hm hx (t i) ⟨(ht i).1.le,(ht i).2.le⟩) i j

/-- Algebraic zero containment uses no inverse, determinant or q<1 assumption. -/
theorem zero_identity {n : ℕ} (F : Vec n → Vec n) (m x : Vec n) (M A : Mat n)
    (hz : F x = 0) (hsec : F x-F m = A *ᵥ (x-m)) :
    x = m-M *ᵥ F m + (1-M*A) *ᵥ (x-m) := by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← hsec,hz]
  simp only [zero_sub,Matrix.mulVec_neg]
  abel

end QuantumAlgorithm.MUB6Root
