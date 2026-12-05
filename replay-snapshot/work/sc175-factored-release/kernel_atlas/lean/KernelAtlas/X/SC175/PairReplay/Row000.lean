import KernelAtlas.X.SC175.PairReplay.SparseRows
import KernelAtlas.X.SC175.PairReplay.Row000Part00
import KernelAtlas.X.SC175.PairReplay.Row000Part01
import KernelAtlas.X.SC175.PairReplay.Row000Part02
import KernelAtlas.X.SC175.PairReplay.Row000Part03
import KernelAtlas.X.SC175.PairReplay.Row000Part04
import KernelAtlas.X.SC175.PairReplay.Row000Part05
import KernelAtlas.X.SC175.PairReplay.Row000Part06
import KernelAtlas.X.SC175.PairReplay.Row000Part07
import KernelAtlas.X.SC175.PairReplay.Row000Part08
import KernelAtlas.X.SC175.PairReplay.Row000Part09
import KernelAtlas.X.SC175.PairReplay.Row000Part10
import KernelAtlas.X.SC175.PairReplay.Row000Part11
import KernelAtlas.X.SC175.PairReplay.Row000Part12
import KernelAtlas.X.SC175.PairReplay.Row000Part13
import KernelAtlas.X.SC175.PairReplay.Row000Part14
import KernelAtlas.X.SC175.PairReplay.Row000Part15
import KernelAtlas.X.SC175.PairReplay.Row000Part16
import KernelAtlas.X.SC175.PairReplay.Row000Part17
import KernelAtlas.X.SC175.PairReplay.Row000Part18
import KernelAtlas.X.SC175.PairReplay.Row000Part19
import KernelAtlas.X.SC175.PairReplay.Row000Part20
import KernelAtlas.X.SC175.PairReplay.Row000Part21
import KernelAtlas.X.SC175.PairReplay.Row000Part22
import KernelAtlas.X.SC175.PairReplay.Row000Part23
import KernelAtlas.X.SC175.PairReplay.Row000Part24
import KernelAtlas.X.SC175.PairReplay.Row000Part25
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

/-- All 408 orthogonal and unbiased tests of the first real label. -/
theorem physical_row0 : allNat 408 pair0 = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [checked0from0, checked0from16, checked0from32, checked0from48, checked0from64, checked0from80, checked0from96, checked0from112, checked0from128, checked0from144, checked0from160, checked0from176, checked0from192, checked0from208, checked0from224, checked0from240, checked0from256, checked0from272, checked0from288, checked0from304, checked0from320, checked0from336, checked0from352, checked0from368, checked0from384, checked0from400]

#print axioms physical_row0
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_row0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
