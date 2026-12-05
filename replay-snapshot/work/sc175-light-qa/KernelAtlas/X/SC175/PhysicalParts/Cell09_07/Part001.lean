import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_07.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix741 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix744 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([2191259679110208314] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([3432551337718456022] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix747 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix747 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix133 = some suffix747 := by
  have h12 : allH [] run_root_8_0 suffix747 = some suffix747 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix747 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 2721461379880983322] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix749 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 4160521219473657862, 4610235390156071430, 4060865883192472738, 0, 0, 3292074159490797662, 2823479896027746926, 0, 17, 17, 3038896214191441442, 2066690441035278842, 0, 3898728621651709958, 4611242877204129814, 3664941169415458822, 4044228523254262078, 4610390257203886466, 4330924754714718214, 4611180857526473230, 0, 3999193514733988314, 3242588373932354186, 4349722764614265734, 3832243544056667398, 0, 2571295908846212078, 3832396410533694574, 0, 1355579379855583490, 3116487326009613746, 4276625250391185938, 3182128705602329498, 0, 5, 2092786468815641570] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_7 T3_8 T4_11 v

theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix786 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_3 ([0, 3601758910948724742, 13, 4456902043083468806, 3889097106345095174, 4087887481225507366, 3970635819273285638] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.l suffix794 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.l ([0, 3102668034757775366, 3237301438366363654, 3156447321893572614, 3417045621758160902, 3444572505404071942, 3416825904233549830, 3547641112089722886, 3336195963452993542, 3174681502234710086, 3326955925506592774, 3336301362193510406, 3493707000828027470] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.r suffix807 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.l T5_4.r ([0, 17, 17, 3156790249756254542, 2499133150202959922, 17, 2760323948782027470, 17, 3737984664435389954, 2954358793175263202, 4611546773377397446, 3395461134688458146, 0, 495, 495, 495, 495, 495, 495, 495, 17, 0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 3871574024161359530, 3218912657265690154, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.l suffix877 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.l ([0, 3628310369093312518, 3434980684042604550, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.r suffix881 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.l T4_11.r T5_4.r ([0, 3647084784265633798, 3299819928864954018, 3273496812033974478, 2859183239368381874, 3592553415102493662, 4393833937745117190, 3894754051123843918, 4492192386798804998, 3914949572849309562, 3737051051822833670, 0, 495, 495, 495, 687, 495, 495, 495, 687, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 3916487552733102086, 4178304558927188062, 3691553123829400642, 3164078595492551106, 3636508118998849658] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.l suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.l ([3273259316834853606] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.r suffix923 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.l T5_4.r ([0, 17, 17, 17, 17, 2571111191638860702, 1625671929821546658, 2291800053761434810, 17, 2822723433045780010, 2327389047305648706] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.l suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.l ([3417322037774962694] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.r suffix935 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_8.r T4_11.r T5_4.r ([0, 2922154468288676430, 2417839271443072506, 3345316911598239870, 3057007371195360274, 2687756181855831242, 3129302458936574334, 0, 495, 687, 495, 687, 687, 687, 687, 687, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 3556731230662410246, 3445043733953998854, 2741984094763959030, 2093615282384807562, 3192168135816806678, 2768803383004382338, 3173876660741031042, 2858527930496694466, 3556533095637263030, 3407606531289151242, 2489421876533045258, 2921578324894910090] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.l suffix979 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.l ([0, 21, 4610565935031486026, 21, 0, 495, 495, 495, 495, 495, 495, 495, 495, 3574557259322421254, 0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 495, 495, 495, 495, 495, 495, 495, 495, 3547289598729342982, 0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 21, 4609889138031917006, 21, 4609835511071086578, 0, 1147, 495, 495, 1147, 495, 495, 1147, 1147, 1147, 1147, 495, 1147, 495, 1147, 1147, 1147, 21, 0, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 495, 495, 1147, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 495, 495, 4609768581294482514, 21, 3718592313192924298, 4168749965975208510, 21, 21, 21, 4610217987005262078, 21, 4609708097472313190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_8_11_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix1102 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l ([4611458995817879450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_8_11_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r ([3395338091425175954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_8_11_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix1104 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_8_11_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix1129 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_8_11_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix1145 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_8_11_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix1170 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_8_11_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix1181 = some suffix1214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1214
  | decide +kernel

theorem ok_root_8_11_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix1214 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_8_11_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix1247 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l ([4610421696376441190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_8_11_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix1248 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r ([3700906077466925862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_8_11_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix1249 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_8_11_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix1264 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_8_11_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix1271 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l ([0, 495, 3940326039578028950, 495, 495, 1147, 3593869504759213166, 495, 495, 495, 495, 1147, 495, 495, 495, 495, 495, 495, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_8_11_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix1293 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r ([0, 495, 495, 745673773478526974, 3763995976851958862, 3440009087428156730, 495, 495, 3782365788556500298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_8_11_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix1302 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_8_11_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix1335 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_8_11_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l suffix1367 = some suffix1368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.l ([3433978231219296834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1368
  | decide +kernel

theorem ok_root_8_11_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r suffix1368 = some suffix1368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1368
  | decide +kernel

theorem ok_root_8_11_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l suffix1368 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.l ([3870352556559440162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_8_11_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.l.r T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_8_11_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.l ([3227664770190744066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_8_11_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r suffix1371 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_8_11_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l suffix1372 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.l ([3871230985123395578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_8_11_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.l.r T5_4.r.r ([2758412263822990258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_8_11_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.l ([3464659858010151786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_8_11_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r suffix1375 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_8_11_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.l ([3797473386414742194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_8_11_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.l T4_11.l.r T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_8_11_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.l ([4610882126169135838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_8_11_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_8_11_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l suffix1379 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_8_11_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r suffix1399 = some suffix1410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.r T3_8.l.r T4_11.l.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1410
  | decide +kernel

theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.r suffix1101 = some suffix1410 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.l T4_11.l T5_4.r suffix1102 = some suffix1410
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_8_11_4_b9_b0
            · exact ok_root_8_11_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_8_11_4_b9_b2
            · exact ok_root_8_11_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_8_11_4_b9_b4
            · exact ok_root_8_11_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_8_11_4_b9_b6
            · exact ok_root_8_11_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_8_11_4_b9_b8
            · exact ok_root_8_11_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_8_11_4_b9_b10
            · exact ok_root_8_11_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_8_11_4_b9_b12
            · exact ok_root_8_11_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
            · exact ok_root_8_11_4_b9_b14
            · exact ok_root_8_11_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
            · exact ok_root_8_11_4_b9_b16
            · exact ok_root_8_11_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_8_11_4_b9_b18
            · exact ok_root_8_11_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_8_11_4_b9_b20
            · exact ok_root_8_11_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_8_11_4_b9_b22
            · exact ok_root_8_11_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_8_11_4_b9_b24
            · exact ok_root_8_11_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_8_11_4_b9_b26
            · exact ok_root_8_11_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_8_11_4_b9_b28
            · exact ok_root_8_11_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_8_11_4_b9_b30
            · exact ok_root_8_11_4_b9_b31

theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_4.l suffix1410 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_8.l T4_11.r T5_4.l ([0, 21, 21, 3754226492069838854, 3780940467230572550, 21, 21, 0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 21, 4546779793380810758, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_8_11_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix1433 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_8_11_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix1449 = some suffix1466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1466
  | decide +kernel

theorem ok_root_8_11_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix1466 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l ([4608077450412573470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_8_11_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix1467 = some suffix1468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r ([3896139771822479698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1468
  | decide +kernel

theorem ok_root_8_11_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix1468 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_8_11_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r suffix1501 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_8_11_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l suffix1534 = some suffix1557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1557
  | decide +kernel

theorem ok_root_8_11_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r suffix1557 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.l T3_8.l.r T4_11.r.r T5_4.r.r ([0, 495, 495, 495, 687, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

theorem ok_root_8_11_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l suffix1588 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_8_11_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r suffix1598 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.l T5_4.r.r ([4609551944875325066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_8_11_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l suffix1599 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_8_11_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r suffix1600 = some suffix1601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.l T4_11.r.r T5_4.r.r ([3832570828139125402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1601
  | decide +kernel

theorem ok_root_8_11_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l suffix1601 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_8_11_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r suffix1633 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.l T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_8_11_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l suffix1666 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.l ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_8_11_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r suffix1684 = some suffix1717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_7.r.r T3_8.l.r T4_11.r.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 3688455682707290634, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1717
  | decide +kernel

theorem ok_root_8_11_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l suffix1717 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.l ([4347197761762891746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_8_11_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_8_11_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l suffix1719 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_8_11_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r suffix1719 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_7.r.l T3_8.l.l T4_11.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_8_11_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l suffix1719 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_7.r.l T3_8.l.r T4_11.r.l T5_4.r.l ([4312047556298831330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
