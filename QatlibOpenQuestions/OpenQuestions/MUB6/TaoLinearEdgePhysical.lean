module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearEdge
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

/-!
# Orthogonality of labelled vectors forces an inequality at their original midpoints
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoLinearEdge

open TaoPhaseGrid Qatlib.MUB.TaoGraph

noncomputable def phasor (z : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ))

theorem phasor_add (s t : ℝ) : phasor (s+t) = phasor s * phasor t := by
  unfold phasor
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem phasor_int (n : ℤ) : phasor n = 1 := by
  unfold phasor
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

private theorem star_phasor (t : ℝ) : star (phasor t) = phasor (-t) := by
  unfold phasor
  rw [Complex.star_def, ← Complex.exp_conj]
  push_cast
  simp [map_ofNat]

noncomputable def clusterMidpoint (c : Fin 5 → ℕ) : Fin 6 → ℝ :=
  Fin.cases 0 (fun i => (2*(c i : ℝ)+1)/192)

def differenceIndex (a b : ℕ) : Fin 576 :=
  ⟨6*((b+96-a)%96), by have := Nat.mod_lt (b+96-a) (by decide : 0 < 96); omega⟩

def midpointIndices (a b : Fin 5 → ℕ) : Fin 6 → Fin 576 :=
  Fin.cases 0 (fun i => differenceIndex (a i) (b i))

private theorem difference_phase (a b : ℕ) (ha : a < 96) :
    phasor (((2*(b:ℝ)+1)/192) - (2*(a:ℝ)+1)/192) = exactPhase (differenceIndex a b).val := by
  let n : ℤ := (((b+96-a)/96 : ℕ) : ℤ) - 1
  have hn : (b:ℤ) - (a:ℤ) = (((b+96-a)%96 : ℕ) : ℤ) + 96*n := by
    dsimp [n]
    omega
  have hr : (b:ℝ) - (a:ℝ) = (((b+96-a)%96 : ℕ) : ℝ) + 96*(n:ℝ) := by
    have mapped := congrArg (Int.cast : ℤ → ℝ) hn
    push_cast at mapped
    exact mapped
  have split : ((2*(b:ℝ)+1)/192) - (2*(a:ℝ)+1)/192 = (differenceIndex a b).val / (576:ℝ) + n := by
    simp only [differenceIndex, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hr]
  rw [split, phasor_add]
  rw [phasor_int, mul_one]
  unfold phasor exactPhase
  push_cast
  ring_nf

private theorem index_phase (a b : Fin 5 → ℕ) (ha : ∀ i, a i < 96) (j : Fin 6) :
    phasor (clusterMidpoint b j - clusterMidpoint a j) = exactPhase (midpointIndices a b j).val := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [clusterMidpoint, midpointIndices, phasor, exactPhase]
  · exact difference_phase (a i) (b i) (ha i)

/-- A unit global phase and a displacement measured in cycles describe the
same rays as the normalized flat vectors; scaling inner products preserves zero. -/
theorem orthogonal_labels (a b : Fin 155) (ca cb : Fin 5 → ℕ) (ha : ∀ i, ca i < 96)
    (x y : Fin 6 → ℝ) (g₁ g₂ : ℂ) (hg₁ : ‖g₁‖ = 1) (hg₂ : ‖g₂‖ = 1)
    (hx : Real.sqrt (∑ i, x i ^ 2) ≤ actualLabelRadius a)
    (hy : Real.sqrt (∑ i, y i ^ 2) ≤ actualLabelRadius b)
    (orth : ∑ i, star (g₁ * phasor (clusterMidpoint ca i + x i)) *
      (g₂ * phasor (clusterMidpoint cb i + y i)) = 0) :
    100 * (sumRe (midpointIndices ca cb)^2 + sumIm (midpointIndices ca cb)^2) ≤
      169 * (10^8 : ℤ)^2 := by
  have factor (i : Fin 6) :
      star (g₁ * phasor (clusterMidpoint ca i + x i)) * (g₂ * phasor (clusterMidpoint cb i + y i)) =
      (star g₁ * g₂) * (exactPhase (midpointIndices ca cb i).val * phasor (y i - x i)) := by
    rw [star_mul', star_phasor, ← index_phase ca cb ha i, ← phasor_add]
    have eqn : -(clusterMidpoint ca i + x i) + (clusterMidpoint cb i + y i) =
        (clusterMidpoint cb i - clusterMidpoint ca i) + (y i - x i) := by ring
    rw [← eqn, phasor_add (-(clusterMidpoint ca i + x i)) (clusterMidpoint cb i + y i)]
    ring
  simp only [factor, ← Finset.mul_sum] at orth
  have nonzero : star g₁ * g₂ ≠ 0 := by
    intro hz
    have h := congrArg norm hz
    rw [norm_mul, norm_star, hg₁, hg₂, norm_zero] at h
    norm_num at h
  apply necessary a b (midpointIndices ca cb) x y hx hy
  exact (mul_eq_zero.mp orth).resolve_left nonzero

run_cmd
  for ax in (← Lean.collectAxioms ``orthogonal_labels) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in physical Tao orthogonality: {ax}"

end QatlibOpenQuestions.MUB6.TaoLinearEdge
