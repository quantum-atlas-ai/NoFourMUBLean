import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part015

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10 : run_root T3_10 suffix17877 = some suffix17934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2954368480056829330, 2801246617449514218, 3009230490069483526, 2613665926512549894, 2704291796705435654, 2506423602784370694, 2497759391019319302, 2811912492377784326, 2650530144361693190, 1, 2613350019674080254, 3001917299753902086, 2768019399425638406, 0, 0, 2812994392841048070, 2650899292120252422, 2155777148251640238, 2254811682740592646, 0, 7187700120054314, 0, 1660371180427149318, 224040456703721478, 0, 0, 3344144405882015750, 1, 2407687496208588806, 1, 1939295637542215686, 2155731697443028998, 0, 2993206331150622726, 853893166949842950, 1705442060898934790, 881423981392183302, 502657130674619602, 0, 1299987779662332310, 1, 619856275326165910, 935565311860105222, 0, 7243426443224546, 7885593658130782, 21, 21, 0, 1, 0, 2002793745038270470, 1759362785145233414, 268821452853870598, 1818540843055358282, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17934
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix17934 = some suffix17953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2010975026810984002, 1966071718725607430, 1768388350555123718, 2128728624344339430, 13, 2407555709968408582, 2281780358923599878, 3055889791815999494, 2732078537474875398, 976181604518998954, 1396115255290114278, 241962986982844794, 7433973243070858, 7390602264774970, 0, 0, 7539655095306338, 7680675665578090, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17953
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_6.v) T1_1 T2_6 L3 L4 L5 suffix0 = some suffix17953 := by
  have h12 : allH [] run_root suffix17953 = some suffix17953 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
