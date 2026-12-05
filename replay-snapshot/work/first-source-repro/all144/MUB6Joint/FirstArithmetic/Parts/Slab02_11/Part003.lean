import MUB6Joint.FirstArithmetic.Parts.Slab02_11.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_3_11 : run_root_3 T4_11 suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2545 = some suffix3130 := by
  have h12 : allH [] run_root_3 suffix3130 = some suffix3130 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix3130 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 4607767597661170290, 4607952100958423730, 13, 0, 13, 13, 13, 4059599246467369586, 3906855090918550202, 13, 13, 13, 13, 0, 13, 13, 13, 3807960617111816770, 13, 13, 0, 13, 13, 0, 4185145882441919090, 13, 0, 13, 3245239361723681546, 3064998619597368186, 3011034588537170998, 0, 13, 13, 13, 3636902996016704186, 13, 3425181037081397898, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 0, 3398537670738504370, 13, 3290521648358738650, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 0, 13, 13, 13, 13, 0, 2894099327824481318, 3380400127136262922, 3682106117789379338, 2400414551513124314, 3263508846637149018, 0, 2471744952634695686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3241 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1607780866372016314, 1301536701395666218, 13, 0, 13, 13, 0, 13, 1932040500279373454, 0, 13, 13, 0, 13, 0, 2515823347530402902, 2957140927177001690, 17, 2966359232236636906, 2426734115125177322, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3262 = some suffix3264 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1220472883295285670, 785072294991929350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3264
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3264 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 13, 13, 13, 13, 13, 2614629861119806210, 0, 0, 0, 13, 0, 0, 159222477001384382, 2676677501583159110, 3109216579043700590, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3281 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1, 13, 1749771607894421246, 13, 2640596263331540990, 13, 2334967284261371902, 13, 1, 1, 2145886760789024766, 2659630673757777734, 0, 3263218575450147878, 0, 0, 2020410717437435686, 13, 2452808714516700950, 0, 0, 686658203422746338, 0, 3145355772372626750, 3501365787630169150, 689057286386822906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3308 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1534246560469184510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3310 = some suffix3312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([9004135098969262, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3312
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3312 = some suffix3314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1098875552595304326, 2004099164044770018] ++ tail) = some tail from by
      intro tail
      rfl) suffix3314
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_11.v) T1_2 T2_11 L3 L4 L5 suffix0 = some suffix3314 := by
  have h12 : allH [] run_root suffix3314 = some suffix3314 := rfl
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


end MUB6Joint.Seed0Native.Slab02_11
