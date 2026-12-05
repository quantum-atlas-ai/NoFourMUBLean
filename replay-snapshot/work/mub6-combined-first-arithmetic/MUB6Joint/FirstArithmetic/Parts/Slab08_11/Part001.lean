import MUB6Joint.FirstArithmetic.Parts.Slab08_11.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_11_2 : run_root_4_11 T5_2 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_4_11_3 : run_root_4_11 T5_3 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix1077 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_6 ([0, 2695987410209650010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix1079 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_7 ([0, 3381302828729407314, 3610995257357756146, 3228066745024812250, 3485017578734204442, 3539307305385890422, 3962987356632757474, 0, 3665029751282550298, 3818143462779110786, 1, 3782290536080901514, 1, 4124818717717513338, 3989482661837669578, 4449086875959608142, 4611540990584525462, 0, 9, 9, 5, 9, 3420114632621160550, 0, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 1, 9, 9, 1, 9, 9, 9, 3011335514083203002, 9, 9, 9, 9, 9, 2993391553037342562, 9, 9, 0, 9, 9, 3200794140781647842, 9, 3209854176724064114, 3353969373389911730, 3363068588024051554, 9, 3065782943343482882, 3209880556413171578, 3183003741996587002, 9, 3218962591178016562, 3399106584862881290, 3381214988058343130, 9, 2795303271889336442, 2957362498320398402, 5, 9, 9, 3119492170805155610, 3047504687813392370, 9, 2714308916060289122, 2912405735603353586, 2795426245393012858, 9, 9, 3101583419901195922, 2984577524231837570, 0, 3362976564054693570, 1, 3182410864711120570, 3110458591861249874, 5, 3425710737576170626, 0, 3381118145135834946, 3655925752055264562, 3683149045778765378, 5, 5, 3038515054974916586, 2930604151986944146, 5, 3299715157528638962, 3182761840848983858, 5, 5, 3083666328171344406, 0, 9, 3353987042885277362, 3547650648725173586, 3547711877778937442, 9, 3772812831749182866, 9, 3399141863724074570, 3655873473713149010, 3619941081530054034, 9, 3583789585885103506, 3944104030253470398, 3917134856859927658, 9, 9, 3326613910638122426, 3236585623677884162, 9, 9, 3466119817121281594, 9, 9, 3362783556814558410, 0, 9, 9, 3952736699770402114, 3817663581788862042, 9, 9, 4168848089621664778, 4042755799795660082, 9, 3592730350586017354, 3961893595815113922, 3781810869838919170, 9, 3817848939691988266, 4223032203026920286, 4051939097004307618, 9, 9, 5, 5, 9, 9, 4060524315722454098, 3880397639345919402, 9, 9, 3799561827939398946, 3547412716127229586, 9, 9, 4087695661816247206, 3844527378159596834, 9, 9, 3673444184921305878, 0, 9, 9, 21, 4249833614997992482, 9, 21, 9, 9, 4457149221064421910, 4313051350296752990, 9, 9, 4547141997235032646, 9, 9, 9, 4114453084732281994, 9, 4330494131609138070, 9, 9, 4357806309680509502, 4141633252688868302, 9, 9, 9, 4411708733360878238, 0, 0, 4061302658285646454, 4088473141091177530, 4610741396238144038, 3574187980337338066, 3727469375947232006, 4468710295304402278, 3826054874982773818, 4150534821518283542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_4_11_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.l T4_11.l T5_8.l suffix1283 = some suffix1283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.l T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1283
  | decide +kernel

theorem ok_root_4_11_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.l T4_11.l T5_8.r suffix1283 = some suffix1283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1283
  | decide +kernel

theorem ok_root_4_11_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.l T4_11.r T5_8.l suffix1283 = some suffix1283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1283
  | decide +kernel

theorem ok_root_4_11_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.l T4_11.r T5_8.r suffix1283 = some suffix1283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1283
  | decide +kernel

theorem ok_root_4_11_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.r T4_11.l T5_8.l suffix1283 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.r T4_11.l T5_8.l ([4052619561557313794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_4_11_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.r T4_11.l T5_8.r suffix1284 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.r T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_4_11_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.r T4_11.r T5_8.l suffix1284 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_4.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_4_11_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.r T4_11.r T5_8.r suffix1284 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_4.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_4_11_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.l T4_11.l T5_8.l suffix1284 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.l T4_11.l T5_8.l ([3683605850119804770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_4_11_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.l T4_11.l T5_8.r suffix1285 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_4_11_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.l T4_11.r T5_8.l suffix1285 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_4_11_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.l T4_11.r T5_8.r suffix1285 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_4_11_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.r T4_11.l T5_8.l suffix1285 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.r T4_11.l T5_8.l ([0, 3728229220085614338, 3899330984762205842, 13, 3809522789105993394, 4269276120197547514, 4043710167297508898, 4080116457581832250, 4611479580856435994, 3944612318979344378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_4_11_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.r T4_11.l T5_8.r suffix1295 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.r T4_11.l T5_8.r ([3417418484066273946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_4_11_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.r T4_11.r T5_8.l suffix1296 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_4.r T4_11.r T5_8.l ([3755012534460311538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_4_11_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.r T4_11.r T5_8.r suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_4.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_4_11_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.l T4_11.l T5_8.l suffix1297 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.l T4_11.l T5_8.l ([2867681352092145754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_4_11_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.l T4_11.l T5_8.r suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_4_11_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.l T4_11.r T5_8.l suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_4_11_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.l T4_11.r T5_8.r suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_4_11_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.r T4_11.l T5_8.l suffix1298 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.r T4_11.l T5_8.l ([3200600463526394162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_4_11_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.r T4_11.l T5_8.r suffix1299 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.r T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_4_11_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.r T4_11.r T5_8.l suffix1299 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_4.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_4_11_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.r T4_11.r T5_8.r suffix1299 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_4.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_4_11_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.l T4_11.l T5_8.l suffix1299 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.l T4_11.l T5_8.l ([0, 3173943800543442970, 3129048601887512578, 3327417511903975402, 2831419875219732610, 2948548254766618834, 2705433520761919618, 2795593070512822418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_4_11_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.l T4_11.l T5_8.r suffix1307 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_4_11_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.l T4_11.r T5_8.l suffix1307 = some suffix1309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.l T4_11.r T5_8.l ([0, 2993886895911303362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1309
  | decide +kernel

theorem ok_root_4_11_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.l T4_11.r T5_8.r suffix1309 = some suffix1309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1309
  | decide +kernel

theorem ok_root_4_11_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.r T4_11.l T5_8.l suffix1309 = some suffix1528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.r T4_11.l T5_8.l ([0, 3327048707357063058, 3246168120916818122, 3574860490611070866, 3484626444652316458, 3426197928600864922, 3808911486411216650, 13, 3318208719768905570, 3138328097773701378, 3593112452351465218, 3345651160155470114, 3520835681837057770, 3372427540804741338, 0, 4340446133474284682, 4277509546734646738, 4610591321532929050, 21, 4484569842765296874, 13, 4421757414939763686, 4313881571769705818, 4610793898052326270, 4475843560393135402, 4610829670692012790, 4574976301595493434, 21, 4610723306171061298, 4079039674922071346, 3953008816013342338, 4376188885671687362, 4277179409778906714, 4250097480608486498, 4160060273001313698, 4574233160584811478, 4529222942705014098, 4115275373400306858, 3926264475567601202, 4430465375233438730, 4286507829637387738, 4322362006170444734, 4187359171033670946, 4610455733710033686, 4610591424544879762, 3854566713931393306, 2984489589071329290, 2804459609588496698, 3146592409420675138, 2966606088280521218, 3155529746737092522, 2984454215720614186, 3380559842337150938, 3227480778341800482, 2894549649588271098, 2570461656634194322, 0, 3466514760839092130, 3236927515959810306, 3646587947693307818, 3673610146752616106, 3462002141780523018, 3889668184520439434, 3673573983128533058, 3363130027531245458, 3039019941265496386, 3547715601515927426, 3174065773378976138, 3610753433519412850, 3309139385222699042, 3844852262370752042, 3538743191496456250, 3254687386117314594, 2966527009342765458, 5, 5, 3466259979084191538, 3191584025797572786, 3655234876501432106, 5, 3092751463902124082, 2678538646008044034, 3245750306498795586, 2786532076793223810, 3344847696076994322, 2957634511484360946, 3556349387724134114, 3128612383534954810, 2669672021032892978, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 1, 3236875100178733226, 1, 9, 1, 3443917735303878642, 1, 9, 9, 2984977158053599514, 2255709964803996766, 9, 9, 3255061447703439410, 2570777521413987210, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 2570430698510006786, 1, 9, 9, 9, 1, 0, 3862682350948537794, 3682573176563783458, 4123732443179660658, 3952630283366143778, 4042729759408690418, 3889615820278888010, 4348780710786077826, 4222653004659873314, 3853860067215504730, 3583740464344520450, 4141958162669794514, 3889852739265058514, 4078943506309084258, 3862831953249138170, 4412033656226673582, 4231924318633186706, 9, 3425639462593959882, 3916285548552812050, 3655058662591821818, 9, 3646157725114062586, 4168311433458357530, 3952058992586364674, 3610445948220814834, 3245715598867757018, 3880441697120351626, 3493175555581048802, 3853517406134752498, 1979, 4186493241202848842, 1979, 0, 3398924980761319698, 13, 13, 3655454486769014834, 1, 3808259682435233938, 3156086980089321850, 2318364252503800918, 3209782309472999850, 13, 3484660946124896354, 2660576251331484702, 3763601918068955306, 2659964923650710418, 3056378962125838818, 1, 3092055512066292306, 13, 3317376866208971034, 1, 3389003031134599578, 1, 2660379008884570794, 1, 2768121682542418762, 1, 1979, 1, 3236153219398761050, 2065076356424220094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1528
  | decide +kernel

theorem ok_root_4_11_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.r T4_11.l T5_8.r suffix1528 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.r T4_11.l T5_8.r ([0, 2931610316794457246, 13, 1, 1, 2038881591063703206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_4_11_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.r T4_11.r T5_8.l suffix1534 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.r T3_4.r T4_11.r T5_8.l ([0, 3872352414358378122, 4556776412307281194, 3502481101789268162, 5, 3997050664797526130, 3416992276088207266, 2687259200135281226, 3308140222641534874, 0, 4384650512562124082, 3961250128563533658, 4609628475882411050, 4276264848469259866, 4592080063960118282, 4024573202154813138, 4429422532075975778, 3789858256700905242, 4609813503165477702, 4591789449519559994, 4609320656171791190, 4329982417352783290, 4005952637689132570, 5, 4284929773097973002, 3852478243722491738, 4141236651307300130, 3537701026809247738, 3978570366321685874, 3451604722971047962, 4555286655564510118, 3960687848700507826, 4329534787170595874, 3797986370790618874, 0, 13, 3110184148882913666, 3546804614214539442, 13, 13, 13, 3325451070724897242, 2749517946651744994, 13, 13, 3181432536618236490, 2199665376444808414, 3099848740211431970, 4023157032633644674, 2920012619134810730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_4_11_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.r T4_11.r T5_8.r suffix1584 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.r T3_4.r T4_11.r T5_8.r ([2136870069105069154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_4_11_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_4.v).add T4_11.v).add T5_8.v) T1_8 T2_11 T3_4 T4_11 T5_8 suffix1282 = some suffix1585 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_11 T3_4 T4_11 T5_8 suffix1283 = some suffix1585
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1297)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1283)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1283)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1283)
            · exact ok_root_4_11_8_b0
            · exact ok_root_4_11_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1283)
            · exact ok_root_4_11_8_b2
            · exact ok_root_4_11_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
            · exact ok_root_4_11_8_b4
            · exact ok_root_4_11_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
            · exact ok_root_4_11_8_b6
            · exact ok_root_4_11_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1285)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1285)
            · exact ok_root_4_11_8_b8
            · exact ok_root_4_11_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1285)
            · exact ok_root_4_11_8_b10
            · exact ok_root_4_11_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1296)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1295)
            · exact ok_root_4_11_8_b12
            · exact ok_root_4_11_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1297)
            · exact ok_root_4_11_8_b14
            · exact ok_root_4_11_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1299)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1298)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1298)
            · exact ok_root_4_11_8_b16
            · exact ok_root_4_11_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1298)
            · exact ok_root_4_11_8_b18
            · exact ok_root_4_11_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1299)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1299)
            · exact ok_root_4_11_8_b20
            · exact ok_root_4_11_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1299)
            · exact ok_root_4_11_8_b22
            · exact ok_root_4_11_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1309)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1307)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1307)
            · exact ok_root_4_11_8_b24
            · exact ok_root_4_11_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1309)
            · exact ok_root_4_11_8_b26
            · exact ok_root_4_11_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1534)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1528)
            · exact ok_root_4_11_8_b28
            · exact ok_root_4_11_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1584)
            · exact ok_root_4_11_8_b30
            · exact ok_root_4_11_8_b31

theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix1585 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix1586 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix1586 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix1077 = some suffix1586 := by
  have h12 : allH [] run_root_4_11 suffix1586 = some suffix1586 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix948 = some suffix1586 := by
  have h12 : allH [] run_root_4 suffix1586 = some suffix1586 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_5.v).add v.v) T1_8 T2_11 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix1586 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix1587 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix1587 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([3098482859576027898, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix1589 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([0, 0, 3616398590091683370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix1592 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix1592 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix1592 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix1592 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix1592 = some suffix1596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([2490499377750768266, 0, 0, 1334529605957505022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1596
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix1596 = some suffix1603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([2252440929024831486, 9, 0, 9, 1877022797098159526, 683726092726308862, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1603
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix1603 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([0, 9, 3426071214180313002, 9, 3574852832683214818, 9, 9, 0, 9, 9, 3583789216517327138, 3647085253364747186, 3218963097982847578, 3011938201072094334, 4611115633986800286, 3584264016560512430, 9, 2931023035849878686, 3746103967731436346, 3638333935374868102, 9, 3137427636405045466, 2984357682034944890, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3282092365545990362, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9, 2868015917158083530, 9, 3011911529325399230, 1, 1, 1, 1, 9, 1, 1, 9, 9, 0, 9, 9, 0, 1, 1, 1, 1, 0, 2183574567691190270, 2462691389093003262, 1, 1, 1, 1, 1044048453448585214, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

noncomputable def run_root_5_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_5.v).add T4_11.v).add v.v) T1_8 T2_11 T3_5 T4_11 v

theorem ok_root_5_11_0 : run_root_5_11 T5_0 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_1 : run_root_5_11 T5_1 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_2 : run_root_5_11 T5_2 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_3 : run_root_5_11 T5_3 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_4 : run_root_5_11 T5_4 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_5 : run_root_5_11 T5_5 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_6 : run_root_5_11 T5_6 suffix1685 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_5_11_7 : run_root_5_11 T5_7 suffix1685 = some suffix1697 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_7 ([0, 0, 4196622028216091770, 0, 9, 3772874971335509306, 4250238724902544326, 9, 9, 3853324261455385738, 0, 4609084445410538030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1697
  | decide +kernel

theorem ok_root_5_11_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.l T4_11.l T5_8.l suffix1698 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.l T4_11.l T5_8.l ([4340515909512022554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.l T4_11.l T5_8.r suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.l T4_11.r T5_8.l suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.l T4_11.r T5_8.r suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.r T4_11.l T5_8.l suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.r T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.r T4_11.l T5_8.r suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.r T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.r T4_11.r T5_8.l suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.l T3_5.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.r T4_11.r T5_8.r suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.l T3_5.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_5_11_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.l T4_11.l T5_8.l suffix1699 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.l T4_11.l T5_8.l ([0, 4070371172492633730, 4187648823627622474, 4430597127649020130, 4286843184977421834, 4386255962594093162, 4611040300534801730, 4521081867257890850, 4556918674238924410, 4611146068155066682, 4610582672414378226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_5_11_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.l T4_11.l T5_8.r suffix1710 = some suffix1711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.l T4_11.l T5_8.r ([4016476399036489094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1711
  | decide +kernel

theorem ok_root_5_11_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.l T4_11.r T5_8.l suffix1711 = some suffix1712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.l T4_11.r T5_8.l ([4385107464125360426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1712
  | decide +kernel

theorem ok_root_5_11_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.l T4_11.r T5_8.r suffix1712 = some suffix1712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1712
  | decide +kernel

theorem ok_root_5_11_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.r T4_11.l T5_8.l suffix1712 = some suffix1713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.r T4_11.l T5_8.l ([4610385442834447338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1713
  | decide +kernel

theorem ok_root_5_11_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.r T4_11.l T5_8.r suffix1713 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.r T4_11.l T5_8.r ([4277250355110092614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_5_11_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.r T4_11.r T5_8.l suffix1714 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.l T2_11.r T3_5.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_5_11_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.r T4_11.r T5_8.r suffix1714 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.l T2_11.r T3_5.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_5_11_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.l T4_11.l T5_8.l suffix1714 = some suffix1715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.l T4_11.l T5_8.l ([3546806034816109186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1715
  | decide +kernel

theorem ok_root_5_11_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.l T4_11.l T5_8.r suffix1715 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.l T4_11.l T5_8.r ([3546488039975628798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.l T4_11.r T5_8.l suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.l T4_11.r T5_8.r suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.r T4_11.l T5_8.l suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.r T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.r T4_11.l T5_8.r suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.r T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.r T4_11.r T5_8.l suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_8.r T2_11.l T3_5.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.r T4_11.r T5_8.r suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_8.r T2_11.l T3_5.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_5_11_8_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.l T5_8.l.l suffix1717 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.l T5_8.l.l ([3646633031964092178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_5_11_8_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.l T5_8.l.r suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.l T5_8.l.r ([3610665369509554370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_5_11_8_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.r T5_8.l.l suffix1719 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_11.r.l T3_5.l.l T4_11.l.r T5_8.l.l ([4087870952316069618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_11
