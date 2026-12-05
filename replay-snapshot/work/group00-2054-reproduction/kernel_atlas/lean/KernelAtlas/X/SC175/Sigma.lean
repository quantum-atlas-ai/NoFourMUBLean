import KernelAtlas.X.SC175.SigmaOperator
import KernelAtlas.X.SC175.SigmaRows.Row00
import KernelAtlas.X.SC175.SigmaRows.Row01
import KernelAtlas.X.SC175.SigmaRows.Row02
import KernelAtlas.X.SC175.SigmaRows.Row03
import KernelAtlas.X.SC175.SigmaRows.Row04
import KernelAtlas.X.SC175.SigmaRows.Row05
import KernelAtlas.X.SC175.SigmaRows.Row10
import KernelAtlas.X.SC175.SigmaRows.Row11
import KernelAtlas.X.SC175.SigmaRows.Row12
import KernelAtlas.X.SC175.SigmaRows.Row13
import KernelAtlas.X.SC175.SigmaRows.Row14
import KernelAtlas.X.SC175.SigmaRows.Row15
import KernelAtlas.X.SC175.SigmaRows.Row20
import KernelAtlas.X.SC175.SigmaRows.Row21
import KernelAtlas.X.SC175.SigmaRows.Row22
import KernelAtlas.X.SC175.SigmaRows.Row23
import KernelAtlas.X.SC175.SigmaRows.Row24
import KernelAtlas.X.SC175.SigmaRows.Row25
import KernelAtlas.X.SC175.SigmaRows.Row30
import KernelAtlas.X.SC175.SigmaRows.Row31
import KernelAtlas.X.SC175.SigmaRows.Row32
import KernelAtlas.X.SC175.SigmaRows.Row33
import KernelAtlas.X.SC175.SigmaRows.Row34
import KernelAtlas.X.SC175.SigmaRows.Row35
import KernelAtlas.X.SC175.SigmaRows.Row40
import KernelAtlas.X.SC175.SigmaRows.Row41
import KernelAtlas.X.SC175.SigmaRows.Row42
import KernelAtlas.X.SC175.SigmaRows.Row43
import KernelAtlas.X.SC175.SigmaRows.Row44
import KernelAtlas.X.SC175.SigmaRows.Row45
import KernelAtlas.X.SC175.SigmaRows.Row50
import KernelAtlas.X.SC175.SigmaRows.Row51
import KernelAtlas.X.SC175.SigmaRows.Row52
import KernelAtlas.X.SC175.SigmaRows.Row53
import KernelAtlas.X.SC175.SigmaRows.Row54
import KernelAtlas.X.SC175.SigmaRows.Row55

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175
open Hadamard6 NoFourMUBs.KernelAtlas

theorem sigmaOK_ : sigmaOK tabN (frameOf tcfg2 tq2) sigq sigmaq = true := by
  unfold sigmaOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨sigmaGrid, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩
  change allI6 (fun p => allI6 (sigmaCell p)) = true
  simp only [allI6, sigmaRow00, sigmaRow01, sigmaRow02, sigmaRow03, sigmaRow04, sigmaRow05, sigmaRow10, sigmaRow11, sigmaRow12, sigmaRow13, sigmaRow14, sigmaRow15, sigmaRow20, sigmaRow21, sigmaRow22, sigmaRow23, sigmaRow24, sigmaRow25, sigmaRow30, sigmaRow31, sigmaRow32, sigmaRow33, sigmaRow34, sigmaRow35, sigmaRow40, sigmaRow41, sigmaRow42, sigmaRow43, sigmaRow44, sigmaRow45, sigmaRow50, sigmaRow51, sigmaRow52, sigmaRow53, sigmaRow54, sigmaRow55, Bool.and_self]

theorem j1OK_ :j1OK tabN (frameOf tcfg2 tq2) j1q = true := by decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175
