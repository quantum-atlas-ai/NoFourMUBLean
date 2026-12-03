module

public import QatlibOpenQuestions.OpenQuestions.MUB6.CompletionBlockGrams
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- Actual whole-matrix Gram identities give the projected cross-block
displacement identity. The centers are arbitrary rectangular matrices;
this algebraic statement does not certify accepted seed data. -/
theorem completion_center_projected_identity
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (B0 : Matrix (Fin 2) (Fin 4) ℂ) (C0 : Matrix (Fin 4) (Fin 2) ℂ)
    (KB KC GC : Matrix (Fin 4) (Fin 2) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKernel : B0 * KB = 0)
    (hProjection : GC * C0ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ) :
    let E := completionBlockE H
    let B := completionBlockB H
    let C := completionBlockC H
    let D := completionBlockD H
    let dB := B - B0
    let dC := C - C0
    let P := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    P * D * KB = GC * (-(Eᴴ * dB) - dCᴴ * D) * KB := by
  let E := completionBlockE H
  let B := completionBlockB H
  let C := completionBlockC H
  let D := completionBlockD H
  let P := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
  change P * D * KB = GC * (-(Eᴴ * (B - B0)) - (C - C0)ᴴ * D) * KB
  have hCross : Cᴴ * D = -(Eᴴ * B) :=
    (completion_actual_block_grams H hColumn hRow).2.2.2.2.2
  have hCrossK : Cᴴ * (D * KB) = -(Eᴴ * (B * KB)) := by
    have h := congrArg
      (fun M : Matrix (Fin 2) (Fin 4) ℂ => M * KB) hCross
    simpa only [Matrix.mul_assoc, Matrix.neg_mul] using h
  have hCore :
      C0ᴴ * (D * KB) =
        (-(Eᴴ * (B - B0)) - (C - C0)ᴴ * D) * KB := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc,
      hKernel, Matrix.mul_zero, sub_zero, hCrossK]
    abel
  calc
    P * D * KB = GC * (C0ᴴ * (D * KB)) := by
      dsimp only [P]
      rw [← hProjection]
      simp only [Matrix.mul_assoc]
    _ = GC * ((-(Eᴴ * (B - B0)) - (C - C0)ᴴ * D) * KB) := by
      rw [hCore]
    _ = GC * (-(Eᴴ * (B - B0)) - (C - C0)ᴴ * D) * KB := by
      simp only [Matrix.mul_assoc]

end QatlibDev.OpenQuestions.MUB6
