module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourierTaylor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! A single finite tensor test controls a Fourier polynomial on the entire Euclidean unit ball.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FourierTaylor
open Qatlib.Papers.QLinearODE17.TaylorAnalysis

noncomputable def dot (b w : Fin 4 → ℝ) := ∑ j, b j * w j

/-- The real ordered moment at degree k, before dividing by k factorial. -/
noncomputable def moment {ι : Type*} [Fintype ι] (c : ι → ℝ) (a : ι → ℂ)
    (B : ι → Fin 4 → ℝ) (k : ℕ) (p : Fin k → Fin 4) : ℝ :=
  ∑ i, c i * (a i * Complex.I^k).re * ∏ j, B i (p j)

private theorem monomial (z : ℂ) (t : ℝ) (k : ℕ) :
    (z * ((Complex.I * (t:ℂ))^k / (k.factorial:ℂ))).re = (z*Complex.I^k).re * t^k / (k.factorial:ℝ) := by
  have eqn : z * ((Complex.I * (t:ℂ))^k / (k.factorial:ℂ)) =
      (z*Complex.I^k)*((t^k/(k.factorial:ℝ):ℝ):ℂ) := by push_cast; rw [mul_pow]; ring
  rw [eqn,Complex.re_mul_ofReal]
  ring

private theorem projected (z : ℂ) (t : ℝ) :
    (z*taylorPoly 4 (Complex.I*(t:ℂ))).re =
      ∑ k ∈ Finset.range 5, (z*Complex.I^k).re*t^k/(k.factorial:ℝ) := by
  unfold taylorPoly
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact monomial z t k

private theorem by_degree {ι : Type*} [Fintype ι] (c t : ι → ℝ) (a : ι → ℂ) :
    (∑ i, c i*(a i*taylorPoly 4 (Complex.I*(t i:ℂ))).re) =
      ∑ k ∈ Finset.range 5, (∑ i, c i*(a i*Complex.I^k).re*(t i)^k)/(k.factorial:ℝ) := by
  simp_rw [projected,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Numerically bounded moments, coefficient errors and fifth-order tails give a uniform lower bound.
The right-hand side is independent of the direction w. -/
theorem whole_lower {ι : Type*} [Fintype ι] (c d : ι → ℝ) (z a : ι → ℂ) (B : ι → Fin 4 → ℝ)
    (ε : ℝ) (U : Fin 4 → ℝ) (unit : ∀ i, ‖z i‖ = 1) (error : ∀ i, ‖z i-a i‖ ≤ ε)
    (radii : ∀ i, ∑ j, (B i j)^2 ≤ (d i)^2) (dpos : ∀ i, 0 ≤ d i) (upos : ∀ j, 0 ≤ U j)
    (bounds : ∀ j : Fin 4, ∑ p, (moment c a B (j.val+1) p)^2 ≤ ((j.val+1).factorial * U j)^2)
    (w : Fin 4 → ℝ) (ball : ∑ j, (w j)^2 ≤ 1) :
    (∑ i, c i * (a i).re) - (∑ j, U j) - (∑ i, |c i| * (ε+(1+ε)*(d i)^5/120)) ≤
      ∑ i, c i*(z i*Complex.exp (Complex.I*(dot (B i) w:ℂ))).re := by
  classical
  have shifts (i : ι) : |dot (B i) w| ≤ d i := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) w
    have sq := cs.trans (mul_le_mul (radii i) ball (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa only [mul_one,dot] using sq) (dpos i))
  have defect := (abs_le.mp (sum_error c (fun i => dot (B i) w) d z a ε unit error shifts)).1
  rw [by_degree] at defect
  let v := fun k : ℕ => (∑ i, c i*(a i*Complex.I^k).re*(dot (B i) w)^k)/(k.factorial:ℝ)
  have each (j : Fin 4) : -(U j) ≤ v (j.val+1) := by
    let k := j.val+1
    have hk : (0:ℝ)<k.factorial := by positivity
    have q := contraction k (moment c a B k) w ((k.factorial:ℝ)*U j) ball (bounds j) (mul_nonneg hk.le (upos j))
    have eqn := moments k (fun i => c i*(a i*Complex.I^k).re) B w
    change _ = ∑ p, moment c a B k p * ∏ l, w (p l) at eqn
    change -(U j) ≤ (∑ i, c i*(a i*Complex.I^k).re * (∑ l, B i l * w l)^k) / (k.factorial:ℝ)
    rw [eqn,le_div_iff₀ hk]
    linarith [(abs_le.mp q).1]
  have zero : v 0 = ∑ i, c i*(a i).re := by simp [v]
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ => each j)
  rw [Finset.sum_neg_distrib] at lower
  have split : (∑ k ∈ Finset.range 5, v k) = v 0 + ∑ j : Fin 4, v (j.val+1) := by
    rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
    rfl
  change -_ ≤ _ - ∑ k ∈ Finset.range 5, v k at defect
  rw [split,zero] at defect
  linarith

#print axioms whole_lower
run_cmd do
  for ax in ← Lean.collectAxioms ``whole_lower do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FourierTaylor
