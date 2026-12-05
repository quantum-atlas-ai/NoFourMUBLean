import MUB6Joint.FirstArithmetic.Parts.Slab09_06.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_11 : run_root_6 T4_11 suffix2319 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([8934220032315086, 1454659828751990534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix782 = some suffix2321 := by
  have h12 : allH [] run_root_6 suffix2321 = some suffix2321 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

theorem ok_root_7 : run_root T3_7 suffix2321 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3408202865418776582, 1, 8467513111063918, 0, 0, 0, 21, 0, 0, 21, 0, 0, 21, 21, 21, 0, 6678291354462698, 6096345096940838, 1739849770813647642, 0, 0, 3128260122913250178, 2858599521917606826, 0, 0, 7119358409415798, 1038508957431241050, 0, 21, 21, 21, 21, 21, 0, 7566885198900082, 701459474606463826, 8600743313530374, 5, 7451337597734606, 1381100961896709774, 485770209253933054, 1814252488258231966, 8749640435821966, 1733320443235933606, 980969317057175046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2366 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2866886654122005650, 0, 2920586673333703334, 1, 2965658034368016918, 0, 0, 2606213965122040830, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2375 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 9, 0, 9, 9, 2767129991519314366, 9, 2668147651229696342, 9, 9, 9, 9, 2344266727238730102, 2200151513392632774, 2245222848657703214, 9, 9, 9, 0, 0, 0, 6565397204150018, 0, 0, 9, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2402 = some suffix2407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 2260813450482190434, 1846622997095073530, 2540036524433639770, 1928224420780664834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2407
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2407 = some suffix2443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 9, 9, 0, 0, 0, 997812621885024138, 1362515964483749866, 21, 0, 9, 0, 9, 9, 9, 9, 17, 690548488275920890, 0, 9, 1262953434241616314, 232166334083098946, 465966168785345734, 17, 17, 1041600921568717106, 1801446993248681598, 0, 1722706280002005546, 862994006484774142, 2729934513879165402, 2864321399005650942, 0, 6186474681814294, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2443
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_6.v) T1_9 T2_6 L3 L4 L5 suffix0 = some suffix2443 := by
  have h12 : allH [] run_root suffix2443 = some suffix2443 := rfl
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


end MUB6Joint.Seed0Native.Slab09_06
