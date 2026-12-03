module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedPhaseEquation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- Two exact seed phase equations use the same shared phase at coordinate
zero. Their separate remainder bounds follow from one nine-dimensional ball. -/
theorem seed_shared_phase_equations
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0) :
    ∃ rhoX rhoY : ℂ,
      (1 + a + (∑ j, b j)) / Complex.I +
        a * (s 0 : ℂ) +
        (∑ j, b j * (s (Fin.castAdd 4 j).succ : ℂ)) + rhoX = 0 ∧
      (1 + a + (∑ j, c j)) / Complex.I +
        a * (s 0 : ℂ) +
        (∑ j, c j * (s (Fin.natAdd 4 j).succ : ℂ)) + rhoY = 0 ∧
      Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2 ∧
      Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2 := by
  let pX : Fin 5 → ℂ := Fin.cons a b
  let pY : Fin 5 → ℂ := Fin.cons a c
  let tX : Fin 5 → ℝ :=
    Fin.cons (s 0) (fun j => s (Fin.castAdd 4 j).succ)
  let tY : Fin 5 → ℝ :=
    Fin.cons (s 0) (fun j => s (Fin.natAdd 4 j).succ)
  have hDecomp :
      (∑ k : Fin 9, s k ^ 2) =
        s 0 ^ 2 +
          (∑ j : Fin 4, s (Fin.castAdd 4 j).succ ^ 2) +
          (∑ j : Fin 4, s (Fin.natAdd 4 j).succ ^ 2) := by
    rw [Fin.sum_univ_succ,
      Fin.sum_univ_add (a := 4) (b := 4)]
    ring
  have hBNonneg :
      0 ≤ ∑ j : Fin 4, s (Fin.castAdd 4 j).succ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCNonneg :
      0 ≤ ∑ j : Fin 4, s (Fin.natAdd 4 j).succ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hXEnergy : (∑ k, tX k ^ 2) ≤ Rs ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [tX, Fin.cons_zero, Fin.cons_succ]
    linarith [hDecomp, hCNonneg]
  have hYEnergy : (∑ k, tY k ^ 2) ≤ Rs ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [tY, Fin.cons_zero, Fin.cons_succ]
    linarith [hDecomp, hBNonneg]
  have hXUnit : ∀ k, Complex.normSq (pX k) = 1 := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa only [pX, Fin.cons_zero] using ha
    · intro j
      simpa only [pX, Fin.cons_succ] using hb j
  have hYUnit : ∀ k, Complex.normSq (pY k) = 1 := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa only [pY, Fin.cons_zero] using ha
    · intro j
      simpa only [pY, Fin.cons_succ] using hc j
  have hXExact :
      1 + (∑ k, pX k * Complex.exp (Complex.I * (tX k : ℂ))) = 0 := by
    rw [Fin.sum_univ_succ]
    simpa only [pX, tX, Fin.cons_zero, Fin.cons_succ, add_assoc] using hExactX
  have hYExact :
      1 + (∑ k, pY k * Complex.exp (Complex.I * (tY k : ℂ))) = 0 := by
    rw [Fin.sum_univ_succ]
    simpa only [pY, tY, Fin.cons_zero, Fin.cons_succ, add_assoc] using hExactY
  obtain ⟨rhoX, hEqX, hBoundX⟩ :=
    seed_phase_sum_equation pX tX Rs hXUnit hXEnergy hXExact
  obtain ⟨rhoY, hEqY, hBoundY⟩ :=
    seed_phase_sum_equation pY tY Rs hYUnit hYEnergy hYExact
  rw [Fin.sum_univ_succ pX,
    Fin.sum_univ_succ (fun k : Fin 5 => pX k * (tX k : ℂ))] at hEqX
  rw [Fin.sum_univ_succ pY,
    Fin.sum_univ_succ (fun k : Fin 5 => pY k * (tY k : ℂ))] at hEqY
  refine ⟨rhoX, rhoY, ?_, ?_, hBoundX, hBoundY⟩
  · simpa only [pX, tX, Fin.cons_zero, Fin.cons_succ, add_assoc] using hEqX
  · simpa only [pY, tY, Fin.cons_zero, Fin.cons_succ, add_assoc] using hEqY

end QatlibDev.OpenQuestions.MUB6
