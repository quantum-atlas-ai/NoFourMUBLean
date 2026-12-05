import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_03.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10 : run_root T3_10 suffix3976 = some suffix4016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2760272301613128082, 0, 0, 2119835124781554058, 5, 3129399748457405042, 0, 1850341737712125250, 0, 2290892358611628038, 1795922021536756622, 1643055106712663170, 1570551210975124106, 1201700672957839970, 0, 836411695993229022, 269094576532074494, 1939292227522530414, 1660148215303564550, 1552053028296232190, 0, 0, 0, 34824589709922302, 7636325371072222, 1452973836896103998, 953109462462598998, 781920605071101950, 367484135081111550, 1362989804985519758, 827062042368684030, 827061449546739422, 21, 0, 475754496097169406, 7134905479761854, 1, 313739052856250358, 115230505256038398, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4016
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4016 = some suffix4031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([16565476822409214, 485194821997174494, 2337364107563014746, 0, 0, 2039275264948575074, 2544247923521715066, 0, 1435676320228878162, 0, 0, 1164805162068201470, 25843040168161278, 800032485853306878, 7759642991365862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4031
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_3.v) T1_11 T2_3 L3 L4 L5 suffix0 = some suffix4031 := by
  have h12 : allH [] run_root suffix4031 = some suffix4031 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
