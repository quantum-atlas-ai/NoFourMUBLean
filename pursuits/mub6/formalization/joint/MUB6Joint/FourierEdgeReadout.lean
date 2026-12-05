import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! The prescribed chart coordinates detect every derivative direction. -/
namespace MUB6Joint.FourierEdgeReadout
open Filter Topology

/-- A differentiable readout agreeing locally with a nonsingular linear
parameter map forces the phase chart's derivative to be injective. -/
theorem deriv_inj {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {phase : E → F} {readout : F → G} {w : E}
    {A : E →L[ℝ] F} {D : F →L[ℝ] G} (M : E →L[ℝ] G)
    (phase_d : HasFDerivAt phase A w)
    (readout_d : HasFDerivAt readout D (phase w))
    (coordinates : (readout ∘ phase) =ᶠ[𝓝 w] M)
    (parameter_inj : Function.Injective M) : Function.Injective A := by
  have actual := readout_d.comp w phase_d
  have prescribed : HasFDerivAt (readout ∘ phase) M w :=
    M.hasFDerivAt.congr_of_eventuallyEq coordinates
  have equals : D.comp A = M := actual.unique prescribed
  intro u v huv
  apply parameter_inj
  rw [← equals]
  exact congrArg D huv

#print axioms deriv_inj
run_cmd do
  for ax in ← Lean.collectAxioms ``deriv_inj do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.FourierEdgeReadout
