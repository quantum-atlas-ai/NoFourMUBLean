import MUB6Joint.FirstArithmetic.Parts.Slab06_01.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_6 : run_root_9_9 T5_6 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2883 = some suffix3271 := by
  have h12 : allH [] run_root_9_9 suffix3271 = some suffix3271 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

theorem ok_root_9_10 : run_root_9 T4_10 suffix3271 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 0, 2891793183023298594, 2856719088019404578, 2550244601780762970, 2541889025920653426, 2504255114961745610, 2712212719171269746, 5, 2154227915254920794, 0, 2452063903798572370, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix3284 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([3422742838184286698, 3271005964034463754, 3380183251014174018, 3890335218709078534, 0, 4062246782657228894, 2921982169993713034, 3998791492348424926, 3093057391478969914, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2860 = some suffix3294 := by
  have h12 : allH [] run_root_9 suffix3294 = some suffix3294 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix3294 = some suffix3416 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4016470621417545998, 0, 17, 3728978336740684382, 3256099938609845594, 17, 3873024134683418630, 3139007696288838422, 3584432595432636422, 3166028624533533150, 17, 3728977366672905874, 4088950651257881126, 0, 17, 17, 4305246303795770142, 3701790317050074626, 17, 4260236507376672774, 0, 5, 17, 17, 4197177205284044806, 3710964376635847334, 1, 4413525326286811174, 17, 17, 17, 3512804816379347694, 4341448056618375010, 4611270584063672782, 4449422327058273322, 4610839103726387550, 4610979515408642918, 4323453108410311406, 3737984857009026506, 4611524597162795414, 4305437616013173826, 0, 17, 17, 17, 0, 5, 17, 2318727887621985986, 2436313449609827706, 1959063048980018666, 5, 0, 5, 17, 5, 17, 0, 5, 5, 5, 17, 5, 2796732390440326682, 5, 5, 5, 3012905206192199882, 5, 3647911796427470762, 5, 5, 0, 17, 17, 17, 17, 2265306255986367282, 1887004609382439250, 0, 3718753590952067078, 0, 3301135299622868290, 17, 3337112178985537542, 17, 4043482677102075910, 4197351693862416686, 3467767647974351838, 0, 2526515189370140786, 2562545545302529138, 2004098336978748794, 1418630402939754466, 13, 0, 3346170888285852802, 3980702690640090778, 5, 0, 17, 1977076249617184986, 13, 13, 13, 13, 17, 17, 2129837593625389306, 2570477873301129138, 2210348232915626242, 0, 0, 7556658284026650, 0, 8009408067017434, 647260511343033210, 764500983425268298, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3416
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3416 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 0, 0, 17, 2309585754027599930, 1985159455445895442, 13, 13, 2102499336630003978, 0, 1669933869741812410, 7975206596119370] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_1.v) T1_6 T2_1 L3 L4 L5 suffix0 = some suffix3429 := by
  have h12 : allH [] run_root suffix3429 = some suffix3429 := rfl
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


end MUB6Joint.Seed0Native.Slab06_01
