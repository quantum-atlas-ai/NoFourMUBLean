import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9 : run_root T3_9 suffix4555 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1244959258563321198, 653030714615860694, 0, 6380971600346118, 6618285438626546, 6978569403230722, 7128025168144874, 3245021715834607506, 3742657505174290438, 0, 0, 1247229846733734878, 7497367185008858, 2542311079193165830, 512695206808437598, 908321283145738058, 0, 81061158993152066, 8230397437749322, 8054286929750434, 2865989795323551750, 0, 2381977600360325366, 2318434624291955930, 2021443923790815238, 1, 1814101835299447598, 2408462636106650262, 0, 1571320870849914242, 2345517794083062874, 1616040207774541706, 2201209091859940946, 657521163939927162, 8704308114581650, 2003508105353204486, 1183967322062321290, 774130960528287538, 8572160753625490, 1823091441248716202, 1152204630159001594, 0, 2813716233700208902, 0, 2300288283628819706, 1876985102885422874, 0, 13, 0, 3434401646847224870, 0, 0, 0, 0, 2739705886649098238, 1695116900571312126, 0, 3379409544156290190, 3128070685075799254, 2469832725687705062, 0, 0, 1963577050566953730] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4618 = some suffix4637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3155019173067758178, 3271989472241130050, 9, 9, 0, 0, 3197660282879639558, 0, 9, 2246055972427408706, 0, 854852706201274586, 1714820332137645890, 1143039101204662482, 0, 0, 13, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4637
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4637 = some suffix4644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2956621959570357162, 13, 2533653029175561758, 13, 2227390662320557286, 1381470748728659966, 1561236149779860854] ++ tail) = some tail from by
      intro tail
      rfl) suffix4644
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_0.v) T1_2 T2_0 L3 L4 L5 suffix0 = some suffix4644 := by
  have h12 : allH [] run_root suffix4644 = some suffix4644 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
