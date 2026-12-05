import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FourierEdgeParameterMap
open QatlibOpenQuestions.MUB6.FourierEdgeData

/-- The prescribed parameter coordinates are an invertible continuous real map
on the four-dimensional normalized edge coordinates. -/
noncomputable def parameterMap : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  let M := (Rat.castHom ℝ).mapMatrix parameters
  let hM := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr parameters_real)
  (LinearEquiv.ofBijective M.mulVecLin ⟨hM, LinearMap.injective_iff_surjective.mp hM⟩).toContinuousLinearEquiv

/-- The real map uses exactly the coefficients of the published dyadic parameter matrix. -/
theorem source_value (w : Fin 4 → ℝ) (j : Fin 4) :
    parameterMap w j = ∑ k, (parameters j k : ℝ) * w k := rfl

#print axioms source_value
run_cmd do
  for ax in ← Lean.collectAxioms ``source_value do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.FourierEdgeParameterMap
