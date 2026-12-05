import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_10.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_11 : run_root T3_11 suffix9502 = some suffix9525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1660236176476941374, 610976628171217974, 7539280796121642, 844943907004379038, 2074470585071021034, 1597247354160880362, 116104088210373010, 7974957958649626, 1227653118106185686, 1088674848080246874, 161413407948403922, 2408658112383817946, 8204952902625226, 1017716051929995418, 1696699027057285698, 5, 945579996009432306, 512147832564620226, 1345005453989386866, 7269650975890266, 52455499219647242, 1051884553775356514, 7445221278153138] ++ tail) = some tail from by
      intro tail
      rfl) suffix9525
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_10.v) T1_6 T2_10 L3 L4 L5 suffix0 = some suffix9525 := by
  have h12 : allH [] run_root suffix9525 = some suffix9525 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
