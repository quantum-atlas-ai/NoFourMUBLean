import MUB6Joint.FourierSixAngle
import MUB6Joint.SideSigns.Native
import NoFourMUBs.SeedAtlas.XShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Differentiate the original fourth F6-012 chart coordinate at the Fourier center. -/
namespace MUB6Joint.FourierEdgeSignature
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.SeedAtlas.Laurent
open QatlibOpenQuestions.MUB6.FourierNormalSpectrum (cosine)

private def baseIndices : Fin 4 → ℤ := ![1, 2, 2, 4]

private noncomputable def anchor (j : Fin 4) : ℝ := Real.pi * (baseIndices j : ℝ) / 3

private def coef (p : Key) (j : Fin 4) : ℤ := ![p.1, p.2.1, p.2.2.1, p.2.2.2] j

private def phaseIndex (p : Key) : ℤ := ∑ j : Fin 4, coef p j * baseIndices j

private theorem arg_sum (x : Fin 4 → ℝ) (p : Key) : arg x p = ∑ j, (coef p j : ℝ) * x j := by
  simp [arg, coef, Fin.sum_univ_four]

private theorem anchor_cos (p : Key) :
    Real.cos (arg anchor p) = (cosine (phaseIndex p) : ℝ) / 2 := by
  have h : arg anchor p = Real.pi * (phaseIndex p : ℝ) / 3 := by
    rw [arg_sum]
    simp only [anchor, phaseIndex, Int.cast_sum, Int.cast_mul, Fin.sum_univ_four]
    ring
  rw [h]
  exact FourierSixAngle.cos_period _

private theorem slope_table : ∀ j : Fin 4,
    (∑ m : Fin 24, cosine (phaseIndex (SideSigns.modeKey m)) * coef (SideSigns.modeKey m) j) =
      ![24, -12, -12, 6] j := by
  decide +kernel

private theorem slope (v : Fin 4 → ℝ) :
    -(2 : ℝ) * (∑ m : Fin 24, Real.cos (arg anchor (SideSigns.modeKey m)) *
      arg v (SideSigns.modeKey m)) = -24 * v 0 + 12 * v 1 + 12 * v 2 - 6 * v 3 := by
  simp_rw [anchor_cos, arg_sum v]
  have e : (∑ m : Fin 24, ((cosine (phaseIndex (SideSigns.modeKey m)) : ℝ) / 2) *
      (∑ j : Fin 4, (coef (SideSigns.modeKey m) j : ℝ) * v j)) =
      ∑ j : Fin 4, (((∑ m : Fin 24, cosine (phaseIndex (SideSigns.modeKey m)) *
        coef (SideSigns.modeKey m) j : ℤ) : ℝ) / 2) * v j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [e]
  simp only [slope_table, Fin.sum_univ_four]
  norm_num
  ring

/-- The original signed side readout has this exact derivative in the four dephased angles. -/
theorem angle_deriv (v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => -(2 : ℝ) *
      (SideSigns.dephasedSignature
        (fun j => Complex.exp (((anchor j + t * v j : ℝ) : ℂ) * Complex.I))).im)
      (-24 * v 0 + 12 * v 1 + 12 * v 2 - 6 * v 3) 0 := by
  have sine (m : Fin 24) :
      HasDerivAt (fun t : ℝ => Real.sin (arg anchor (SideSigns.modeKey m) +
        t * arg v (SideSigns.modeKey m)))
        (Real.cos (arg anchor (SideSigns.modeKey m)) * arg v (SideSigns.modeKey m)) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (arg v (SideSigns.modeKey m))).const_add
      (arg anchor (SideSigns.modeKey m))).sin)
  have total := (HasDerivAt.fun_sum fun (m : Fin 24) (_ : m ∈ Finset.univ) => sine m).const_mul (-2 : ℝ)
  have same : (fun t : ℝ => -(2 : ℝ) *
      (SideSigns.dephasedSignature
        (fun j => Complex.exp (((anchor j + t * v j : ℝ) : ℂ) * Complex.I))).im) =
      fun t => -(2 : ℝ) * ∑ m : Fin 24,
        Real.sin (arg anchor (SideSigns.modeKey m) + t * arg v (SideSigns.modeKey m)) := by
    funext t
    rw [SideSigns.spectrum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    simp only [arg]
    ring
  rw [same]
  simpa only [slope] using total

/-- The actual nine phases of the right block of the Fourier chart. -/
def rightPhases (P : RMat6) (j : Fin 9) : ℝ :=
  P (.inl ⟨j.val / 3, by omega⟩) (.inr ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩)

private theorem block_read (P : RMat6) :
    rightBlock (phaseMat P) = SideSigns.physicalBlock (rightPhases P) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem dephase_velocity (ν : RMat6) (t : ℝ) :
    SideSigns.freeAngles (rightPhases (F6phase + t • ν)) =
      fun j => anchor j + t * SideSigns.freeAngles (rightPhases ν) j := by
  funext j
  fin_cases j <;>
    simp [SideSigns.freeAngles, rightPhases, F6phase, xidx, anchor, baseIndices,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> norm_num <;> ring

/-- The differential of `y = -2 Im Ψ` on the actual right block of the Fourier phase matrix. -/
theorem physical_deriv (ν : RMat6) :
    let v := SideSigns.freeAngles (rightPhases ν)
    HasDerivAt (fun t : ℝ => -(2 : ℝ) * (psi (rightBlock (phaseMat (F6phase+t • ν)))).im)
      (-24 * v 0 + 12 * v 1 + 12 * v 2 - 6 * v 3) 0 := by
  have eq : (fun t : ℝ => -(2 : ℝ) * (psi (rightBlock (phaseMat (F6phase+t • ν)))).im) =
      (fun t : ℝ => -(2 : ℝ) * (SideSigns.dephasedSignature
          (fun j => Complex.exp (((anchor j + t * SideSigns.freeAngles (rightPhases ν) j : ℝ) : ℂ) *
            Complex.I))).im) := by
    funext t
    rw [block_read, SideSigns.original_signature, dephase_velocity]
    rfl
  rw [eq]
  exact angle_deriv _

#print axioms physical_deriv
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_deriv do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.FourierEdgeSignature
