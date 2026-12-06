import MUB6Joint.SharpAmplitudeBounds
import MUB6Joint.Seed3SharpPhysicalMonomial
import MUB6Joint.SharpRawSeed3Line
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open Matrix Metric Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpAmplitudeLine.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
open SharpRawLine.Seed3 (z u hessian d W source_binding)
open SharpMonomialBoxes.Seed3 (ampTrue velocityTrue curvatureTrue normalTrue)
open MUB6Joint.Seed3SharpPhysicalMonomial
open SharpRawLine (length_toEuclidean)
open SharpRawTensor.Seed3 (physical)
open PhysicalNormalMap (Parameters velocity acceleration)
open PublishedProjection (rawSlopes rawCurvatures rawNormals)
open ProjectedPredictor (Normal projected)
open DirectDifference.Ray (paramCurve normalSpeed)
open NormalGram.Seed0

private theorem abs_dot_le {n : Type*} [Fintype n] (x y : n→ℝ) :
    |∑ i,x i*y i|≤length x*length y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (length_nonneg _) (length_nonneg _))).mp
  rw [sq_abs,mul_pow,square_length,square_length]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem quadratic_le (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (h : Op M c) (p : Fin 4→ℝ) :
    |∑ i,∑ j,M i j*p i*p j|≤c*(length p)^2 := by
  have eq : (∑ i,∑ j,M i j*p i*p j)=∑ i,p i*(M*ᵥp) i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  calc
    _ ≤ length p*length (M*ᵥp) := abs_dot_le p _
    _ ≤ length p*(c*length p) := mul_le_mul_of_nonneg_left (h p) (length_nonneg _)
    _ = _ := by ring

theorem amp_binding (h v : Space) (n : Fin 90) :
    ampTrue h v n = amplitudeMatrix (W h v) (z h v) n := by
  have re : ∀ p : StoredJacobian.P, SharpMonomialBoxes.Seed3.reRow p=realRow p := by decide +kernel
  have im : ∀ p : StoredJacobian.P, SharpMonomialBoxes.Seed3.imRow p=imagRow p := by decide +kernel
  ext i j
  fin_cases j <;> simp [ampTrue,amplitudeMatrix,phasorPair,phasorOrder,
    SharpMonomialBoxes.Seed3.order, re, im, SharpMonomialBoxes.Seed3.wTrue,z,W,physical]; ring

theorem velocity_eq (h v : Space) (p : Parameters) (n : Fin 90) :
    velocity (rawSlopes (u h v)) (fun j=>p j) (phasorPair n).1 (phasorPair n).2 =
      ∑ j, velocityTrue h v n j*p j := rfl

theorem curvature_eq (h v : Space) (p : Parameters) (n : Fin 90) :
    acceleration (rawCurvatures (hessian h v)) (fun j=>p j) (phasorPair n).1 (phasorPair n).2 =
      ∑ i,∑ j, curvatureTrue h v n i j*p i*p j := rfl

theorem normal_eq (h v : Space) (a : Normal) (n : Fin 90) :
    normalSpeed d a (phasorPair n).1 (phasorPair n).2 =
      ∑ j, normalTrue h v n j*a j := rfl

theorem amplitudes (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (n : Fin 90) :
    Op (amplitudeMatrix (W h v) (z h v) n) (ampTable n:ℝ) := by
  rw [←amp_binding]
  exact (physical_bounds h v hh hv n).1

theorem velocities (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (hp : ‖p‖=1) (n : Fin 90) :
    |velocity (rawSlopes (u h v)) (fun j=>p j) (phasorPair n).1 (phasorPair n).2|≤
      (velocityTable n:ℝ) := by
  rw [velocity_eq]
  have t := abs_dot_le (velocityTrue h v n) (fun j=>p j)
  rw [length_toEuclidean p,hp,mul_one] at t
  exact t.trans (physical_bounds h v hh hv n).2.1

theorem curvatures (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (hp : ‖p‖=1) (n : Fin 90) :
    |acceleration (rawCurvatures (hessian h v)) (fun j=>p j) (phasorPair n).1 (phasorPair n).2|≤
      (curvTable n:ℝ) := by
  rw [curvature_eq]
  have t := quadratic_le _ _ (physical_bounds h v hh hv n).2.2.2 (fun j=>p j)
  simpa only [length_toEuclidean p,hp,one_pow,mul_one] using t

theorem normals (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (a : Normal) (ha : ‖a‖=1) (n : Fin 90) :
    |normalSpeed d a (phasorPair n).1 (phasorPair n).2|≤(normalTable n:ℝ) := by
  rw [normal_eq]
  have t := abs_dot_le (normalTrue h v n) (fun j=>a j)
  rw [length_toEuclidean a,ha,mul_one] at t
  exact t.trans (physical_bounds h v hh hv n).2.2.1

theorem amp_nonnegative : ∀ n : Fin 90, 0≤ampTable n := by decide +kernel

theorem sharp_third_physical (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (a : Normal) (hp : ‖p‖=1) (ha : ‖a‖=1)
    (t : ℝ) (ht : t∈Icc 0 (radius:ℝ)) :
    ‖paramCurve (W h v) (z h v) (u h v) (hessian h v) d p a 3 t‖≤(1179/25:ℝ) := by
  have t0 := weighted_third_bound (W h v) (z h v) (velocity (rawSlopes (u h v)) (fun j=>p j))
    (acceleration (rawCurvatures (hessian h v)) (fun j=>p j)) (normalSpeed d a)
    (fun i=>(ampTable i:ℝ)) (fun i=>(velocityTable i:ℝ)) (fun i=>(curvTable i:ℝ))
    (fun i=>(normalTable i:ℝ)) (radius:ℝ) t ht (amplitudes h v hh hv)
    (fun i=>Rat.cast_nonneg.mpr (amp_nonnegative i)) (velocities h v hh hv p hp)
    (curvatures h v hh hv p hp) (normals h v hh hv a ha)
  have b := (Rat.cast_le (K:=ℝ)).mpr third_budget
  simp only [third,speed,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at b
  change ‖projected (W h v) (normalCoefficients (z h v) (normalSpeed d a))
    (velocity (rawSlopes (u h v)) (fun j=>p j)) (acceleration (rawCurvatures (hessian h v)) (fun j=>p j)) 3 t‖≤_
  exact t0.trans (by simpa only [speedTable,mul_assoc] using b)

theorem sharp_fifth_physical (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (hp : ‖p‖=1) (t : ℝ) (ht : t∈Icc 0 (radius:ℝ)) :
    ‖projected (W h v) (z h v) (velocity (rawSlopes (u h v)) (fun j=>p j))
      (acceleration (rawCurvatures (hessian h v)) (fun j=>p j)) 5 t‖≤(53809/500:ℝ) := by
  have t0 := weighted_fifth_bound (W h v) (z h v) (velocity (rawSlopes (u h v)) (fun j=>p j))
    (acceleration (rawCurvatures (hessian h v)) (fun j=>p j))
    (fun i=>(ampTable i:ℝ)) (fun i=>(velocityTable i:ℝ)) (fun i=>(curvTable i:ℝ))
    (radius:ℝ) t ht (amplitudes h v hh hv) (fun i=>Rat.cast_nonneg.mpr (amp_nonnegative i))
    (velocities h v hh hv p hp) (curvatures h v hh hv p hp)
  have b := (Rat.cast_le (K:=ℝ)).mpr fifth_budget
  simp only [fifth,speed,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at b
  exact t0.trans (by simpa only [speedTable,mul_assoc] using b)

run_cmd do
  for n in [``amp_binding,``sharp_third_physical,``sharp_fifth_physical] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpAmplitudeLine.Seed3
