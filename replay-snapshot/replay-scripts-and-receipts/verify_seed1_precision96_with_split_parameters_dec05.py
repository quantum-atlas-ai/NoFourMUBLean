"""Check the original seed 1 bounds against the general tangent soundness theorem."""
from pathlib import Path
from continue_proofs_dec03 import build

workspace = Path(__file__).resolve().parent
numeric = workspace / "seed1-from-original-source-stagec"
native = workspace / "sc175-factored-release"
owner = native / "kernel_atlas/lean/KernelAtlas/Seed1Check"
module = "KernelAtlas.Seed1Check.Precision96"
namespace = "NoFourMUBs.KernelAtlas.Seed1Physical96"
base = (numeric / "numeric/Data.lean").read_text()
tangent = (numeric / "tangent-96-bits/T2Data.lean").read_text()
cfg = "def cfg : Cfg" + base.split("def cfg : Cfg", 1)[1].split("\ndef tab : Tab", 1)[0]
coefficients = "/-- The exact frame" + tangent.split("/-- The exact frame", 1)[1].split("\nend ", 1)[0]
owner.mkdir(parents=True, exist_ok=True)
(owner / "Precision96.lean").write_text(f"""import KernelAtlas.Tangent2S
import Lean.Util.CollectAxioms

/-! The published seed 1 frame and radius bounds at 96-bit tangent precision. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace {namespace}
open NoFourMUBs.KernelAtlas

{cfg}
{coefficients}

/-- The ordinary rational constraints hold at the unchanged published seed. -/
theorem parameters : ParOK cfg pq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The rational tangent coefficients dominate the analytic bounds at depths 0 through 3. -/
theorem tangentParameters : T2ParOK cfg pq t2cfg tq2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms parameters
#print axioms tangentParameters

run_cmd do
  for theoremName in #[``parameters, ``tangentParameters] do
    for ax in ← Lean.collectAxioms theoremName do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {namespace}
""")
build("seed1-96bit-original-tangent-rational-parameters", native, [module],6)
