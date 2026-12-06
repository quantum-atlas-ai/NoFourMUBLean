import MUB6Joint.FineInterval
import MUB6Joint.GramTwoBound
import MUB6Joint.FineMatrixNorm
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpMonomialBoxes
open Orientation FineInterval NormalGram.Seed0

def absUpper (b : RBall) : ℚ := |b.m|+b.r

theorem abs_le_upper {b : RBall} {x : ℝ} (h : b.Mem x) :
    |x|≤(absUpper b:ℝ) := by
  have hx := near (q:=0) (e:=absUpper b) h (by simp [absUpper])
  simpa only [Rat.cast_zero,sub_zero] using hx

def vecMass {m : Type*} [Fintype m] (v : m→RBall) : ℚ :=
  ∑ i, (absUpper (v i))^2

theorem vec_energy_le {m : Type*} [Fintype m] (box : m→RBall) (x : m→ℝ)
    (hx : ∀ i,(box i).Mem (x i)) :
    energy x ≤ (vecMass box:ℝ) := by
  unfold energy vecMass
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := abs_le_upper (hx i)
  have h0 := (abs_nonneg _).trans h
  rw [Rat.cast_pow]
  exact (sq_le_sq).mpr (by simpa only [abs_of_nonneg h0] using h)

theorem vec_length_le {m : Type*} [Fintype m] (box : m→RBall) (x : m→ℝ)
    (hx : ∀ i,(box i).Mem (x i)) (c : ℚ) (hc : 0≤c)
    (hm : vecMass box ≤ c^2) : length x≤(c:ℝ) := by
  apply (sq_le_sq₀ (length_nonneg _) (Rat.cast_nonneg.mpr hc)).mp
  rw [square_length]
  have t : (vecMass box:ℝ)≤(c:ℝ)^2 := by exact_mod_cast hm
  exact (vec_energy_le box x hx).trans t

def crossBox {m : Type*} [Fintype m] (a : m→Fin 2→RBall) : RBall :=
  sumBox (fun i => a i 0*a i 1)

def ampCheck {m : Type*} [Fintype m] (a : m→Fin 2→RBall) (c : ℚ) : Prop :=
  let A := vecMass (fun i=>a i 0)
  let C := vecMass (fun i=>a i 1)
  let B := absUpper (crossBox a)
  0≤c ∧ A≤c^2 ∧ C≤c^2 ∧ B^2≤(c^2-A)*(c^2-C)

instance {m : Type*} [Fintype m] (a : m→Fin 2→RBall) (c : ℚ) :
    Decidable (ampCheck a c) := by unfold ampCheck; infer_instance

theorem amp_op {m : Type*} [Fintype m] (a : m→Fin 2→RBall) (x : Matrix m (Fin 2) ℝ)
    (hx : ∀ i j,(a i j).Mem (x i j)) (c : ℚ) (h : ampCheck a c) : Op x (c:ℝ) := by
  obtain ⟨h0,ha,hc,hbc⟩ := h
  have he0 := vec_energy_le (fun i=>a i 0) (fun i=>x i 0) (fun i=>hx i 0)
  have he1 := vec_energy_le (fun i=>a i 1) (fun i=>x i 1) (fun i=>hx i 1)
  have hcross := abs_le_upper (sum_mem (fun i=>a i 0*a i 1) (fun i=>x i 0*x i 1)
    (fun i=>mul_mem (hx i 0) (hx i 1)))
  change (∑ i,(x i 0)^2)≤_ at he0
  change (∑ i,(x i 1)^2)≤_ at he1
  change |∑ i,x i 0*x i 1|≤(absUpper (crossBox a):ℝ) at hcross
  have a0 : (vecMass (fun i=>a i 0):ℝ)≤(c:ℝ)^2 := by exact_mod_cast ha
  have c0 : (vecMass (fun i=>a i 1):ℝ)≤(c:ℝ)^2 := by exact_mod_cast hc
  have bc : (absUpper (crossBox a):ℝ)^2≤
      ((c:ℝ)^2-(vecMass (fun i=>a i 0):ℝ))*((c:ℝ)^2-(vecMass (fun i=>a i 1):ℝ)) := by
    exact_mod_cast hbc
  apply op_of_gram_two _ _ (Rat.cast_nonneg.mpr h0) (by linarith) (by linarith)
  calc
    (-∑ i,x i 0*x i 1)^2 = (∑ i,x i 0*x i 1)^2 := by ring
    _ ≤ (absUpper (crossBox a):ℝ)^2 := (sq_le_sq).mpr
      (by simpa only [abs_of_nonneg ((abs_nonneg _).trans hcross)] using hcross)
    _ ≤ _ := bc
    _ ≤ _ := mul_le_mul (by linarith only [he0]) (by linarith only [he1])
      (sub_nonneg.mpr c0) (sub_nonneg.mpr (he0.trans a0))

/-- The source H₂ box has radius twice 2^-32 after taking a row difference.
The 4×4 curvature perturbation consumes at most four times that radius. -/
theorem curvature_op (a : Matrix (Fin 4) (Fin 4) RBall) (x : Matrix (Fin 4) (Fin 4) ℝ)
    (hx : ∀ i j,(a i j).Mem (x i j)) (d c : ℝ) (hd : 0≤d)
    (rad : ∀ i j,((a i j).r:ℝ)≤d)
    (hr : Op (fun i j=>((a i j).m:ℝ)) c) :
    Op x (c+4*d) := by
  let ref : Matrix (Fin 4) (Fin 4) ℝ := fun i j=>((a i j).m:ℝ)
  have gap : Op (x-ref) (4*d) := by
    apply NormalGram.FineMatrix.of_entries _ d _ hd (by positivity)
    · intro i j
      exact (hx i j).trans (rad i j)
    · norm_num; ring_nf; exact le_rfl
  have t := NormalGram.FineMatrix.add hr gap
  change Op (ref+(x-ref)) (c+4*d) at t
  rw [show ref+(x-ref)=x by abel] at t
  exact t

#print axioms amp_op
#print axioms curvature_op
run_cmd do
  for n in [``abs_le_upper,``vec_length_le,``amp_op,``curvature_op] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpMonomialBoxes
