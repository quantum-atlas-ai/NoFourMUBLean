import MUB6Joint.SideSigns.Bounds
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace MUB6Joint.SideSigns
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- Four real phases left after dephasing a three-by-three block. -/
def freeAngles (v : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![v 4-v 3-v 1+v 0, v 5-v 3-v 2+v 0, v 7-v 6-v 1+v 0, v 8-v 6-v 2+v 0]

/-- The balanced nine-entry exponent is exactly the four-entry character after dephasing. -/
theorem mode_on_block (v : Fin 9 → ℝ) (k : Fin 24) :
    arg (freeAngles v) (modeKey k) = ∑ h, (exponent k h : ℝ)*v h := by
  fin_cases k <;> simp [arg, freeAngles, exponent, modeKey, Fin.sum_univ_succ] <;> ring

def coords (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ) (j : Fin 13) : ℝ :=
  if h : j.val < 4 then w ⟨j.val,h⟩ else ν ⟨j.val-4,by omega⟩

/-- The unwrapped phase of an actual side of an affine tube, including its normal perturbation. -/
def physical (s : Witness) (lower : Bool) (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ) (h : Fin 9) : ℝ :=
  (s.phases (rowIdx lower h) (colIdx lower h):ℝ) +
    (∑ j : Fin 4, (((s.frame.u (rowIdx lower h) (colIdx lower h) j : ℚ) / s.frame.den : ℚ) : ℝ) * w j) + ν h

private theorem radius_ok (s : Witness) (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ)
    (hw : ∀ i, |w i| ≤ (s.radius : ℝ)) (hn : ∀ h, |ν h| ≤ (s.normal:ℝ)) (j : Fin 13) :
    |coords w ν j| ≤ (radius s j : ℝ) := by
  by_cases a : j.val < 4
  · simpa only [coords, radius, a, dite_true, ite_true] using hw ⟨j.val,a⟩
  · simpa only [coords, radius, a, dite_false, ite_false] using hn ⟨j.val-4,by omega⟩

private theorem phase_dot (s : Witness) (lower : Bool) (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ) (k : Fin 24) :
    (center s lower k : ℝ) + ∑ j, (slope s lower k j : ℝ)*coords w ν j =
    ∑ h, (weight lower k h : ℝ)*physical s lower w ν h := by
  let A (h : Fin 9) := (weight lower k h : ℝ)
  let U (h : Fin 9) (i : Fin 4) : ℝ := ((s.frame.u (rowIdx lower h) (colIdx lower h) i : ℚ) / s.frame.den : ℚ)
  have ti (i : Fin 4) :
      (slope s lower k (i.castAdd 9) : ℝ)*coords w ν (i.castAdd 9) = (∑ h, A h*U h i)*w i := by
    simp [slope, coords, A, U, i.isLt]
  have ni (h : Fin 9) :
      (slope s lower k (Fin.natAdd 4 h) : ℝ)*coords w ν (Fin.natAdd 4 h) = A h*ν h := by
    simp [slope, coords, A, Fin.natAdd]
  rw [Fin.sum_univ_add (a := 4) (b := 9), Finset.sum_congr rfl (fun i _ => ti i),
    Finset.sum_congr rfl (fun h _ => ni h)]
  have inner : (∑ i : Fin 4, (∑ h, A h*U h i)*w i) = ∑ h, A h * (∑ i, U h i*w i) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [inner]
  simp only [center, Rat.cast_sum, Rat.cast_mul, physical, A, U, mul_add, Finset.sum_add_distrib]
  ring

/-- Any certified lower bound for the modes gives the corresponding sign on the actual block. -/
theorem physical_sign (s : Witness) (lower : Bool)
    (cert : ∀ x : Fin 13 → ℝ, (∀ j, |x j| ≤ (radius s j : ℝ)) →
      (1:ℝ)/20 < ∑ k, Real.sin ((center s lower k : ℝ) + ∑ j, (slope s lower k j : ℝ)*x j))
    (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ)
    (hw : ∀ i, |w i| ≤ (s.radius : ℝ)) (hn : ∀ h, |ν h| ≤ (s.normal:ℝ)) :
    let x := freeAngles (physical s lower w ν)
    (1:ℝ)/20 < (if lower then -1 else 1) *
      (dephasedSignature (fun i => Complex.exp ((x i:ℂ)*Complex.I))).im := by
  dsimp only
  have h := cert (coords w ν) (radius_ok s w ν hw hn)
  simp_rw [phase_dot] at h
  rw [spectrum]
  simp_rw [mode_on_block]
  cases lower
  · simpa [weight] using h
  · simpa [weight, Finset.sum_neg_distrib] using h

#print axioms physical_sign
end MUB6Joint.SideSigns
