import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_11 : run_root T3_11 suffix12825 = some suffix12849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1452973836637174514, 304547136018078642, 2011217880484419962, 1218443609078192658, 6905868778973754, 6951012919429530, 1181941116859239274, 2127607784247744490, 1190665780282067378, 9, 925350476286807002, 9, 9, 4312241653420136714, 21, 3235607642006972378, 9, 5, 3763260183589951450, 13, 3816941429851969730, 3101548264042797370, 2642581684423236218, 2759631028082449098] ++ tail) = some tail from by
      intro tail
      rfl) suffix12849
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_8.v) T1_9 T2_8 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
