import MUB6Joint.SeedThreeC1
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)
open NormalGram (lift)
open MUB6Joint.GenericSeedC1 (convertMatrix)

namespace MUB6Joint.SeedThreeC1Audit

/-- The independent consumer states the original publication data directly,
not the internal names of the analytic proof. -/
theorem source_exact (w : Fin 4 → ℝ) (hw : wnorm w ≤ (SourceData.Seed3.radius:ℝ)) :
    0 < seedR (seedOf (rationalPoint SourceData.Seed3.theta +
      lift SourceData.Seed3.frame *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix Hadamard6.I6 Hadamard6.I6 ℤ,
        RepO 1 (seedOf (rationalPoint SourceData.Seed3.theta +
          lift SourceData.Seed3.frame *ᵥ w)) (phaseMat Q) ∧
          frob (Q - convertMatrix (lift SourceData.Seed3.storedPhase) -
            tang (fun k => convertMatrix (lift (SourceData.Seed3.storedU k))) w - wind N)
            ≤ (SourceData.Seed3.budget:ℝ) :=
  MUB6Joint.GenericSeedC1.Seed3.hC1 w hw

#print axioms source_exact
run_cmd do
  for ax in ← Lean.collectAxioms ``source_exact do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.SeedThreeC1Audit
