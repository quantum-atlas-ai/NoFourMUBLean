import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_09.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2 : run_root_9 T4_2 suffix4199 = some suffix5915 := by
  have h12 : allH [] run_root_9_2 suffix5915 = some suffix5915 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

theorem ok_root_9_3 : run_root_9 T4_3 suffix5915 = some suffix5973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 3101361668620462650, 13, 3020024196536191970, 1, 3545743136768671750, 0, 3654021994250246530, 5, 0, 4284761637170698882, 3416068285389359714, 3546364811653794902, 3226908304829360994, 0, 5, 4096551970268452090, 2947792275649861874, 3664162090182866858, 2948364270779242010, 5, 2831393147341248490, 4329701735212784186, 5, 4275719253476351086, 5, 3001685988549335882, 0, 3754260470293284218, 3443441727076034394, 3881122122689319830, 3308826319912306394, 3254536833096492794, 3699689508763904450, 4609759698898590074, 3736017373255129794, 3465827783247292730, 3272137910396132990, 0, 13, 3038416827976345746, 13, 2912166504677722530, 3465528716394580586, 13, 3344160225091693410, 3263139411786885594, 3136950661709007802, 13, 4518232039173922358, 3834137791064456710, 3379810789892934686, 3334723653651668014, 0, 4473631379690938366, 3352728332851486390, 3254009067396664646, 3191178575039524094] ++ tail) = some tail from by
      intro tail
      rfl) suffix5973
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix5973 = some suffix5984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([3155097001555389018, 0, 0, 3969785515477046118, 4249210874012864518, 4059593810013852398, 3608908129927503878, 4221811027136237574, 0, 4373724239874757422, 3871232174082496362] ++ tail) = some tail from by
      intro tail
      rfl) suffix5984
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix5984 = some suffix5990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([4033977813722731262, 0, 3862401987110769834, 4024373235549213770, 0, 3726555341324818082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5990
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix5990 = some suffix5991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([3164651581471725594] ++ tail) = some tail from by
      intro tail
      rfl) suffix5991
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix5991 = some suffix5991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5991
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix5991 = some suffix5993 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([2391099145494268982, 2516480617871665778] ++ tail) = some tail from by
      intro tail
      rfl) suffix5993
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix5993 = some suffix5993 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5993
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix5993 = some suffix5993 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5993
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix5993 = some suffix5993 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5993
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4191 = some suffix5993 := by
  have h12 : allH [] run_root_9 suffix5993 = some suffix5993 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix5993 = some suffix6031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 13, 13, 0, 0, 2415214118179483646, 2650262834329619790, 2731195686947069910, 2785661094354349214, 3270924427260968958, 3163594027205012830, 0, 13, 3415358606569455622, 0, 0, 2920751491508313822, 2884854635407535214, 3289686115757572094, 3091853092574399750, 3064981028383067390, 13, 0, 3654726153905152006, 0, 3645857419576265666, 0, 0, 3845067778377652090, 17, 2840621398483802226, 1589168142300260954, 1472673269343373954, 17, 1652819637690247634, 1715868645962005798, 8302786908654622, 7629435203521314] ++ tail) = some tail from by
      intro tail
      rfl) suffix6031
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix6031 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1184442422627551706, 17, 17, 3255044588305389402, 8713421690833482, 17, 17, 17, 0, 7761802185337870] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_9.v) T1_7 T2_9 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
