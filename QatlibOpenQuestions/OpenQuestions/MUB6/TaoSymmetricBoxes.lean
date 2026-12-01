module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearEdgePhysical
import Lean.Util.CollectAxioms

/-!
# Permutation, conjugation and winding symmetries of a five-phase Tao column test
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoBoxes

open TaoLinearEdge

/-- A closed box for the modulus-six equation of a single column, in cycles. -/
def Excluded (u : Fin 5 → ℝ) (r : ℝ) : Prop :=
  ∀ x : Fin 5 → ℝ, (∀ j, |x j| ≤ r) →
    Complex.normSq (1 + ∑ j, phasor (u j + x j)) ≠ 6

private theorem periodic (u : ℝ) (n : ℤ) : phasor (u+n) = phasor u := by
  unfold phasor
  have p : Complex.exp (Complex.I * ((2 * Real.pi * (n:ℝ) : ℝ) : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, p, mul_one]

/-- Permuting the five terms and changing each midpoint by an integer
preserves exclusion of the entire closed box, including points on faces. -/
theorem reindex (u v : Fin 5 → ℝ) (r : ℝ) (perm : Fin 5 ≃ Fin 5) (n : Fin 5 → ℤ)
    (eqn : ∀ i, u (perm i) = v i + n i) (hv : Excluded v r) : Excluded u r := by
  intro x hx hu
  apply hv (fun i => x (perm i)) (fun i => hx (perm i))
  have term (i : Fin 5) : phasor (u (perm i) + x (perm i)) = phasor (v i + x (perm i)) := by
    rw [eqn i, add_right_comm, periodic]
  have total : (∑ j, phasor (u j + x j)) = ∑ j, phasor (v j + x (perm j)) := by
    calc
      _ = ∑ j, phasor (u (perm j) + x (perm j)) := (Equiv.sum_comp perm _).symm
      _ = _ := Finset.sum_congr rfl fun i _ => term i
  rwa [total] at hu

/-- Complex conjugation reverses every displacement without changing
the squared modulus of the overlap. -/
theorem conjugate (u : Fin 5 → ℝ) (r : ℝ) (hu : Excluded u r) :
    Excluded (fun i => -u i) r := by
  intro x hx eqn
  apply hu (fun i => -x i) (fun i => by simpa using hx i)
  have flip (t : ℝ) : (starRingEnd ℂ) (phasor t) = phasor (-t) := by
    unfold phasor
    rw [← Complex.exp_conj]
    push_cast
    simp [map_ofNat]
  have c : (starRingEnd ℂ) (1 + ∑ j, phasor (-u j + x j)) =
      1 + ∑ j, phasor (u j + -x j) := by
    rw [map_add, map_one, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [flip]
    congr 1
    ring
  rw [← c, Complex.normSq_conj]
  exact eqn

run_cmd
  for decl in #[``reindex, ``conjugate] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in the symmetries of a Tao rejected box: {ax}"

end QatlibOpenQuestions.MUB6.TaoBoxes
