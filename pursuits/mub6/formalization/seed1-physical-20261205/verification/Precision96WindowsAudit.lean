import MUB6Joint.SecondArithmetic.Precision96.Window0000
import MUB6Joint.SecondArithmetic.Precision96.Window0003
import MUB6Joint.SecondArithmetic.Precision96.Window0100
import MUB6Joint.SecondArithmetic.Precision96.Window0104
import MUB6Joint.SecondArithmetic.Precision96.Window0106
import MUB6Joint.SecondArithmetic.Precision96.Window0110
import MUB6Joint.SecondArithmetic.Precision96.Window0111
import MUB6Joint.SecondArithmetic.Precision96.Window0202
import MUB6Joint.SecondArithmetic.Precision96.Window0204
import MUB6Joint.SecondArithmetic.Precision96.Window0205
import MUB6Joint.SecondArithmetic.Precision96.Window0206
import MUB6Joint.SecondArithmetic.Precision96.Window0207
import MUB6Joint.SecondArithmetic.Precision96.Window0208
import MUB6Joint.SecondArithmetic.Precision96.Window0309
import MUB6Joint.SecondArithmetic.Precision96.Window0400
import MUB6Joint.SecondArithmetic.Precision96.Window0401
import MUB6Joint.SecondArithmetic.Precision96.Window0404
import MUB6Joint.SecondArithmetic.Precision96.Window0405
import MUB6Joint.SecondArithmetic.Precision96.Window0409
import MUB6Joint.SecondArithmetic.Precision96.Window0410
import MUB6Joint.SecondArithmetic.Precision96.Window0411
import MUB6Joint.SecondArithmetic.Precision96.Window0500
import MUB6Joint.SecondArithmetic.Precision96.Window0501
import MUB6Joint.SecondArithmetic.Precision96.Window0502
import MUB6Joint.SecondArithmetic.Precision96.Window0505
import MUB6Joint.SecondArithmetic.Precision96.Window0511
import MUB6Joint.SecondArithmetic.Precision96.Window0603
import MUB6Joint.SecondArithmetic.Precision96.Window0610
import MUB6Joint.SecondArithmetic.Precision96.Window0611
import MUB6Joint.SecondArithmetic.Precision96.Window0703
import MUB6Joint.SecondArithmetic.Precision96.Window0704
import MUB6Joint.SecondArithmetic.Precision96.Window0705
import MUB6Joint.SecondArithmetic.Precision96.Window0710
import MUB6Joint.SecondArithmetic.Precision96.Window0801
import MUB6Joint.SecondArithmetic.Precision96.Window0802
import MUB6Joint.SecondArithmetic.Precision96.Window0805
import MUB6Joint.SecondArithmetic.Precision96.Window0806
import MUB6Joint.SecondArithmetic.Precision96.Window0807
import MUB6Joint.SecondArithmetic.Precision96.Window0808
import MUB6Joint.SecondArithmetic.Precision96.Window0903
import MUB6Joint.SecondArithmetic.Precision96.Window1000
import MUB6Joint.SecondArithmetic.Precision96.Window1001
import MUB6Joint.SecondArithmetic.Precision96.Window1004
import MUB6Joint.SecondArithmetic.Precision96.Window1005
import MUB6Joint.SecondArithmetic.Precision96.Window1010
import MUB6Joint.SecondArithmetic.Precision96.Window1100
import MUB6Joint.SecondArithmetic.Precision96.Window1101
import MUB6Joint.SecondArithmetic.Precision96.Window1102
import MUB6Joint.SecondArithmetic.Precision96.Window1105
import MUB6Joint.SecondArithmetic.Precision96.Window1111
import Lean.Util.CollectAxioms
import Lean.Elab.Command

run_cmd do
  for decl in [
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0000.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0003.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0100.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0104.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0106.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0110.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0111.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0202.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0204.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0205.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0206.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0207.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0208.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0309.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0400.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0401.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0404.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0405.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0409.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0410.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0411.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0500.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0501.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0502.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0505.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0511.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0603.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0610.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0611.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0703.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0704.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0705.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0710.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0801.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0802.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0805.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0806.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0807.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0808.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window0903.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1000.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1001.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1004.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1005.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1010.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1100.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1101.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1102.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1105.checked,
    ``NoFourMUBs.KernelAtlas.Seed1Precision96.Window1111.checked] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
