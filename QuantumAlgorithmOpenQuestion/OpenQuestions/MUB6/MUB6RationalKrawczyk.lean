import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RootEnclosureBounds
open QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge

namespace Qatlib.MUB6Root

open scoped BigOperators Matrix
abbrev QVec (n : ℕ) := Fin n → ℚ
abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
structure Witness (n : ℕ) where
  M : QMat n
  f : QVec n
  fr : QVec n
  C : QMat n
  D : QMat n

def midpoint {n : ℕ} (b : Box (Fin n)) : QVec n := fun i => (b.lower i+b.upper i)/2
def radius {n : ℕ} (b : Box (Fin n)) : QVec n := fun i => (b.upper i-b.lower i)/2
def valid {n : ℕ} (b : Box (Fin n)) (w : Witness n) : Prop :=
  (∀ i, b.lower i ≤ b.upper i) ∧ (∀ i, 0 ≤ w.fr i) ∧ ∀ i j, 0 ≤ w.D i j
instance {n : ℕ} (b : Box (Fin n)) (w : Witness n) : Decidable (valid b w) := by
  unfold valid
  letI (i : Fin n) : Decidable (∀ j : Fin n, 0 ≤ w.D i j) :=
    @Fintype.decidableForallFintype (Fin n) (fun j => 0 ≤ w.D i j)
      (fun _ => inferInstance) inferInstance
  infer_instance

def imageCenter {n : ℕ} (b : Box (Fin n)) (w : Witness n) : QVec n := midpoint b-w.M *ᵥ w.f
def imageRadius {n : ℕ} (b : Box (Fin n)) (w : Witness n) : QVec n := fun i =>
  (∑ k, |w.M i k| * w.fr k) +
    ∑ j, (|(1-w.M*w.C) i j| + ∑ k, |w.M i k| * w.D k j)*radius b j

def imageBox {n : ℕ} (b : Box (Fin n)) (w : Witness n) : Box (Fin n) :=
  ⟨fun i => imageCenter b w i-imageRadius b w i, fun i => imageCenter b w i+imageRadius b w i⟩

def Bounds {n : ℕ} (F : Vec n → Vec n) (J : Vec n → Mat n)
    (b : Box (Fin n)) (w : Witness n) : Prop :=
  (∀ i, |F (fun j => (midpoint b j : ℝ)) i-(w.f i : ℝ)| ≤ (w.fr i : ℝ)) ∧
  ∀ y, b.Contains y → ∀ i j, |J y i j-(w.C i j : ℝ)| ≤ (w.D i j : ℝ)

theorem midpoint_mem {n : ℕ} (b : Box (Fin n)) (hb : ∀ i, b.lower i ≤ b.upper i) :
    b.Contains (fun i => (midpoint b i : ℝ)) := by
  intro i
  have h : (b.lower i : ℝ) ≤ (b.upper i : ℝ) := by exact_mod_cast hb i
  dsimp [midpoint]
  push_cast
  constructor <;> linarith

/-- Executable exact-rational Krawczyk box contains every actual zero in the input box. -/
theorem image_contains_zero {n : ℕ} (F : Vec n → Vec n) (J : Vec n → Mat n)
    (hd : AlongDerivative F J) (b : Box (Fin n)) (w : Witness n)
    (hv : valid b w) (hb : Bounds F J b w) (x : Vec n)
    (hx : b.Contains x) (hz : F x=0) : (imageBox b w).Contains x := by
  let m : Vec n := fun i => (midpoint b i : ℝ)
  let M : Mat n := fun i j => (w.M i j : ℝ)
  let C : Mat n := fun i j => (w.C i j : ℝ)
  let D : Mat n := fun i j => (w.D i j : ℝ)
  obtain ⟨A,hsec,hA⟩ := exists_secant F J hd b m x (midpoint_mem b hv.1) hx C D hb.2
  have hr (i : Fin n) : |x i-m i| ≤ (radius b i : ℝ) :=
    midpoint_bound (b.lower i) (b.upper i) (x i) (hx i).1 (hx i).2
  have hD (i j : Fin n) : 0 ≤ D i j := by
    dsimp [D]
    exact_mod_cast hv.2.2 i j
  intro i
  have h := zero_image_bound F m x (fun i => (w.f i : ℝ)) (fun i => (w.fr i : ℝ))
    (fun i => (radius b i : ℝ)) M A C D hz hsec hb.1 hr hA hD i
  have hc : (imageCenter b w i : ℝ)=(m-M *ᵥ (fun i => (w.f i : ℝ))) i := by
    simp [imageCenter,Matrix.mulVec,dotProduct,m,M]
  have he : (imageRadius b w i : ℝ)=
      (∑ k, |M i k| * (w.fr k : ℝ)) + ∑ j, errorMatrix M C D i j*(radius b j : ℝ) := by
    dsimp only [imageRadius, errorMatrix, M, C, D]
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite]
    rfl
  rw [← hc,← he,abs_le] at h
  change ((imageCenter b w i-imageRadius b w i : ℚ) : ℝ) ≤ x i ∧
    x i ≤ ((imageCenter b w i+imageRadius b w i : ℚ) : ℝ)
  push_cast
  constructor <;> linarith [h.1,h.2]
end Qatlib.MUB6Root
