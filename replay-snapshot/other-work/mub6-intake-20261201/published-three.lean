/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Published Qatlib matrix witnesses, replayed on the NoFourMUBS native lock. -/
set_option autoImplicit false
namespace NoFourMUBs.OQ.PublishedThree
open scoped Matrix
abbrev MatrixSix := Matrix (Fin 6) (Fin 6) ℂ

noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
noncomputable def omegaBar : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

noncomputable def H : MatrixSix :=
  !![1,1,1,1,1,1;
     1,omega,omegaBar,1,omega,omegaBar;
     1,omegaBar,omega,1,omegaBar,omega;
     1,1,1,-1,-1,-1;
     1,omega,omegaBar,-1,-omega,-omegaBar;
     1,omegaBar,omega,-1,-omegaBar,-omega]

noncomputable def K : MatrixSix :=
  !![1,1,1,1,1,1;
     omega,omegaBar,1,omega,omegaBar,1;
     omega,1,omegaBar,omega,1,omegaBar;
     Complex.I,Complex.I,Complex.I,-Complex.I,-Complex.I,-Complex.I;
     Complex.I*omega,Complex.I*omegaBar,Complex.I,
       -Complex.I*omega,-Complex.I*omegaBar,-Complex.I;
     Complex.I*omega,Complex.I,Complex.I*omegaBar,
       -Complex.I*omega,-Complex.I,-Complex.I*omegaBar]

/-- The square of the real square root of three is three. -/
private theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

set_option maxHeartbeats 6000000 in

/-- The Gram matrix of `H` is six times the identity. -/
theorem H_gram : Hᴴ * H = (6 : ℂ) • (1 : MatrixSix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt_three_sq]

set_option maxHeartbeats 6000000 in

/-- The Gram matrix of `K` is six times the identity. -/
theorem K_gram : Kᴴ * K = (6 : ℂ) • (1 : MatrixSix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [K, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt_three_sq]

/-- Every entry of `H` has squared norm one. -/
theorem H_entry_normSq (i j : Fin 6) : Complex.normSq (H i j) = 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [H, omega, omegaBar, Complex.normSq_apply] <;>
    nlinarith [sqrt_three_sq]

/-- Every entry of `K` has squared norm one. -/
theorem K_entry_normSq (i j : Fin 6) : Complex.normSq (K i j) = 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [K, omega, omegaBar, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [sqrt_three_sq]

set_option maxHeartbeats 6000000 in

/-- Every entry of the relative Gram matrix of `H` and `K` has squared norm six. -/
theorem HK_entry_normSq (i j : Fin 6) :
    Complex.normSq ((Hᴴ * K) i j) = 6 := by
  have h4 : (Real.sqrt 3) ^ 4 = 9 := by nlinarith [sq_nonneg ((Real.sqrt 3)^2 - 3), sqrt_three_sq]
  fin_cases i <;> fin_cases j <;>
    norm_num [H, K, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [sqrt_three_sq, h4]

end NoFourMUBs.OQ.PublishedThree
