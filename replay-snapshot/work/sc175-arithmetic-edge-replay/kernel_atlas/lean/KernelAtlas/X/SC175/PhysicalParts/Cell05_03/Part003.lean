import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_03.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3 : run_root_10 T4_3 suffix3970 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix3971 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix3971 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix3971 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix3971 = some suffix3972 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([1967639728365801478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3972
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix3972 = some suffix3973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([2624840290278547462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3973
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix3973 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([2687191636562108422, 3237048578848301062, 3845192771672268998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix3976 = some suffix3979 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([1, 3344470951548616710, 4312894429572440070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3979
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix3979 = some suffix3982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([3636606793572352006, 4608636798907392254, 4329773899952358938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3982
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix635 = some suffix3982 := by
  have h12 : allH [] run_root_10 suffix3982 = some suffix3982 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix3982 = some suffix4031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1116386938692635562, 8696186087025506, 1044700933243541930, 2309245253187541034, 4608411936970982862, 0, 0, 0, 396313372508621322, 2147731006457649242, 0, 4609541328546928898, 4087792395503015898, 4608740687277565618, 4609778557810677114, 4610306872661250958, 0, 4610714854432070090, 4430799766045071554, 4611576381841963530, 4610155848274208634, 4187402079420598386, 4610608941989631650, 4313705179536955370, 4439992271277922146, 4610653681632789786, 4610926403977188514, 4611330504003458554, 0, 4007434016672245906, 0, 4159946583992964490, 0, 3899102782564603962, 4259917895053613378, 4439683563331262026, 4530106660504803186, 3998181708733093474, 4331816739558922034, 4448832182554727626, 4611277891181958626, 2993558913745426242, 0, 3519768392459083782, 4240555257277317678, 0, 3753339864488493062, 21, 4275501842796586914] ++ tail) = some tail from by
      intro tail
      rfl) suffix4031
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_3.v) T1_5 T2_3 L3 L4 L5 suffix0 = some suffix4031 := by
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
