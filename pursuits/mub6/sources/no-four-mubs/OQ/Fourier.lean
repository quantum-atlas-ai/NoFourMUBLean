import NoFourMUBs.X.Radius0175
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A separate strict consumer of the numerical Fourier-neighbourhood certificate. -/

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.OQ

/-- No exact Hadamard matrix in the closed radius-7/40 Fourier neighbourhood extends to four bases. -/
theorem noQuartetNearFourier
    (H : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
    (hH : Hadamard6.IsHadamard H) (hd : X.dph H ≤ 7 / 40) : ¬ QuartetEdge H :=
  X.no_quartet_near_F6_r0175 H hH hd

open Lean in
run_cmd do
  for axiomName in ← collectAxioms ``noQuartetNearFourier do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "noQuartetNearFourier depends on {axiomName}"

end NoFourMUBs.OQ
