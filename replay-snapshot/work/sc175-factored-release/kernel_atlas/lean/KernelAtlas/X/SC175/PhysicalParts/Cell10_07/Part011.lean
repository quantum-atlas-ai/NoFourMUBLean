import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.r suffix10249 = some suffix10250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.r ([4305437255681229110] ++ tail) = some tail from by
      intro tail
      rfl) suffix10250
  | decide +kernel

theorem ok_root_3_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.l suffix10250 = some suffix10251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.l ([3557021355686363142] ++ tail) = some tail from by
      intro tail
      rfl) suffix10251
  | decide +kernel

theorem ok_root_3_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.r suffix10251 = some suffix10251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10251
  | decide +kernel

theorem ok_root_3_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.l suffix10251 = some suffix10252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.l ([3547829360690447206] ++ tail) = some tail from by
      intro tail
      rfl) suffix10252
  | decide +kernel

theorem ok_root_3_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.r suffix10252 = some suffix10253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10253
  | decide +kernel

theorem ok_root_3_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.l suffix10253 = some suffix10288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.l ([0, 3030012161416905734, 3435221778930688830, 2768882547765888322, 3093088944571049162, 3065865036759524746, 3129108945371767526, 3934967406016635134, 2723943308406604954, 0, 79, 21, 79, 79, 79, 79, 79, 79, 3092838256188147066, 79, 79, 79, 79, 3309164969461162422, 21, 3048017763582141254, 3565773391197815302, 3164860665761907970, 4051322391229125826, 2732721809535780482, 3484422725585032842, 3281945459754541950, 4060602002778497622, 2993816238546666730, 3610479534309688410] ++ tail) = some tail from by
      intro tail
      rfl) suffix10288
  | decide +kernel

theorem ok_root_3_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.r suffix10288 = some suffix10295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.r ([0, 21, 4610269950266917222, 21, 4608380211975960026, 4293813822273099578, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10295
  | decide +kernel

theorem ok_root_3_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.l suffix10295 = some suffix10304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.l ([0, 2354788876312135186, 4611629489112615038, 2777872154562389162, 3228126564254311382, 2354604158639130562, 2885817808779548690, 2723688221717161522, 3218868676666582522] ++ tail) = some tail from by
      intro tail
      rfl) suffix10304
  | decide +kernel

theorem ok_root_3_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.r suffix10304 = some suffix10309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.r ([0, 3710090889588229218, 21, 3709075576892430498, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10309
  | decide +kernel

theorem ok_root_3_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.l suffix10309 = some suffix10313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.l ([0, 13, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10313
  | decide +kernel

theorem ok_root_3_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.r suffix10313 = some suffix10314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10314
  | decide +kernel

theorem ok_root_3_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.l suffix10314 = some suffix10317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.l ([0, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10317
  | decide +kernel

theorem ok_root_3_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.r suffix10317 = some suffix10318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.r ([4609944493621798210] ++ tail) = some tail from by
      intro tail
      rfl) suffix10318
  | decide +kernel

theorem ok_root_3_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.l suffix10318 = some suffix10345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.l ([0, 3039020497409069062, 3111209547947085830, 3484336192947666950, 2652615926485405854, 0, 79, 3601517224716685318, 2724629402778677350, 79, 79, 3466067153562161158, 9, 9, 79, 3318058497403199494, 3547272066974498822, 3210420286041255942, 3520619617128083462, 2912823542636244998, 3434366823984353286, 2147950348239630806, 2822536895009763774, 3236787720969039878, 3537966607105282054, 3021173249690800134, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10345
  | decide +kernel

theorem ok_root_3_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.r suffix10345 = some suffix10350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.r ([0, 3870898882966528006, 3781407174399406086, 3951340505022345222, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10350
  | decide +kernel

theorem ok_root_3_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.l suffix10350 = some suffix10356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.l ([0, 2040126565872956366, 2607580427597468142, 3453632506525749254, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10356
  | decide +kernel

theorem ok_root_3_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.r suffix10356 = some suffix10359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.r ([0, 3557242660030173190, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10359
  | decide +kernel

theorem ok_root_3_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.l suffix10359 = some suffix10360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.l ([3556683650067013638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10360
  | decide +kernel

theorem ok_root_3_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.r suffix10360 = some suffix10360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10360
  | decide +kernel

theorem ok_root_3_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.l suffix10360 = some suffix10361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.l ([4611136361875558694] ++ tail) = some tail from by
      intro tail
      rfl) suffix10361
  | decide +kernel

theorem ok_root_3_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.r suffix10361 = some suffix10362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.r ([4610051800608920174] ++ tail) = some tail from by
      intro tail
      rfl) suffix10362
  | decide +kernel

theorem ok_root_3_8_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10363 = some suffix10396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10396
  | decide +kernel

theorem ok_root_3_8_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10396 = some suffix10428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r ([0, 79, 179, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 179, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10428
  | decide +kernel

theorem ok_root_3_8_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10428 = some suffix10461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10461
  | decide +kernel

theorem ok_root_3_8_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10461 = some suffix10494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 4611362217144337926, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10494
  | decide +kernel

theorem ok_root_3_8_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10494 = some suffix10495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l ([3493768736654802950] ++ tail) = some tail from by
      intro tail
      rfl) suffix10495
  | decide +kernel

theorem ok_root_3_8_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10495 = some suffix10496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r ([3916347029569830918] ++ tail) = some tail from by
      intro tail
      rfl) suffix10496
  | decide +kernel

theorem ok_root_3_8_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10496 = some suffix10519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10519
  | decide +kernel

theorem ok_root_3_8_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10519 = some suffix10540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10540
  | decide +kernel

theorem ok_root_3_8_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10540 = some suffix10573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l ([0, 39, 39, 39, 39, 79, 79, 79, 79, 39, 39, 39, 39, 39, 79, 39, 79, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10573
  | decide +kernel

theorem ok_root_3_8_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10573 = some suffix10606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 4607575713154037594, 79, 79, 79, 79, 79, 79, 39, 79, 39, 79, 79, 79, 79, 79, 39, 79, 39, 79, 39, 79, 39, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10606
  | decide +kernel

theorem ok_root_3_8_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix10606 = some suffix10639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l ([0, 39, 79, 79, 79, 79, 79, 79, 79, 39, 39, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 39, 39, 79, 79, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10639
  | decide +kernel

theorem ok_root_3_8_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix10639 = some suffix10672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 39, 79, 39, 79, 39, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10672
  | decide +kernel

theorem ok_root_3_8_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix10672 = some suffix10705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10705
  | decide +kernel

theorem ok_root_3_8_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix10705 = some suffix10726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10726
  | decide +kernel

theorem ok_root_3_8_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix10726 = some suffix10759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10759
  | decide +kernel

theorem ok_root_3_8_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix10759 = some suffix10790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10790
  | decide +kernel

theorem ok_root_3_8_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10790 = some suffix10823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 39, 79, 39, 79, 179, 179, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 39, 79, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10823
  | decide +kernel

theorem ok_root_3_8_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10823 = some suffix10856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r ([0, 79, 179, 79, 179, 79, 21, 79, 79, 79, 179, 79, 79, 79, 79, 79, 79, 179, 179, 179, 179, 3753366071159730182, 4139933008918138886, 79, 3905987900654743590, 179, 179, 39, 179, 79, 179, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10856
  | decide +kernel

theorem ok_root_3_8_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10856 = some suffix10889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 79, 79, 79, 79, 79, 79, 79, 79, 9, 79, 79, 79, 79, 79, 39, 39, 39, 79, 39, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10889
  | decide +kernel

theorem ok_root_3_8_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10889 = some suffix10922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 799, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 179, 9, 9, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10922
  | decide +kernel

theorem ok_root_3_8_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10922 = some suffix10923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l ([3398864191970611206] ++ tail) = some tail from by
      intro tail
      rfl) suffix10923
  | decide +kernel

theorem ok_root_3_8_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10923 = some suffix10924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r ([3942806780038557702] ++ tail) = some tail from by
      intro tail
      rfl) suffix10924
  | decide +kernel

theorem ok_root_3_8_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10924 = some suffix10925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l ([3066419746858397702] ++ tail) = some tail from by
      intro tail
      rfl) suffix10925
  | decide +kernel

theorem ok_root_3_8_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10925 = some suffix10948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10948
  | decide +kernel

theorem ok_root_3_8_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10948 = some suffix10981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10981
  | decide +kernel

theorem ok_root_3_8_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10981 = some suffix11014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r ([0, 39, 79, 39, 79, 39, 79, 39, 79, 39, 39, 39, 39, 39, 79, 39, 39, 39, 179, 39, 39, 39, 79, 39, 79, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix11014
  | decide +kernel

theorem ok_root_3_8_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix11014 = some suffix11047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix11047
  | decide +kernel

theorem ok_root_3_8_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix11047 = some suffix11080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r ([0, 39, 79, 39, 79, 39, 79, 79, 79, 39, 39, 39, 39, 39, 39, 39, 79, 39, 39, 39, 79, 39, 79, 39, 79, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix11080
  | decide +kernel

theorem ok_root_3_8_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix11080 = some suffix11113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l ([0, 79, 79, 39, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79, 39, 79, 39, 39, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11113
  | decide +kernel

theorem ok_root_3_8_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix11113 = some suffix11144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 39, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11144
  | decide +kernel

theorem ok_root_3_8_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix11144 = some suffix11177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79, 39, 39, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11177
  | decide +kernel

theorem ok_root_3_8_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix11177 = some suffix11210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 39, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11210
  | decide +kernel

theorem ok_root_3_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.l suffix10362 = some suffix11210 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.l suffix10363 = some suffix11210
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
            · exact ok_root_3_8_11_b24_b0
            · exact ok_root_3_8_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
            · exact ok_root_3_8_11_b24_b2
            · exact ok_root_3_8_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
            · exact ok_root_3_8_11_b24_b4
            · exact ok_root_3_8_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10519)
            · exact ok_root_3_8_11_b24_b6
            · exact ok_root_3_8_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10573)
            · exact ok_root_3_8_11_b24_b8
            · exact ok_root_3_8_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
            · exact ok_root_3_8_11_b24_b10
            · exact ok_root_3_8_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10705)
            · exact ok_root_3_8_11_b24_b12
            · exact ok_root_3_8_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_3_8_11_b24_b14
            · exact ok_root_3_8_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10823)
            · exact ok_root_3_8_11_b24_b16
            · exact ok_root_3_8_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10889)
            · exact ok_root_3_8_11_b24_b18
            · exact ok_root_3_8_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_3_8_11_b24_b20
            · exact ok_root_3_8_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
            · exact ok_root_3_8_11_b24_b22
            · exact ok_root_3_8_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10981)
            · exact ok_root_3_8_11_b24_b24
            · exact ok_root_3_8_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11047)
            · exact ok_root_3_8_11_b24_b26
            · exact ok_root_3_8_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
            · exact ok_root_3_8_11_b24_b28
            · exact ok_root_3_8_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
            · exact ok_root_3_8_11_b24_b30
            · exact ok_root_3_8_11_b24_b31

theorem ok_root_3_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.r suffix11210 = some suffix11419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.r ([0, 0, 21, 21, 21, 21, 179, 179, 79, 0, 21, 21, 799, 79, 79, 4610580279676916834, 799, 21, 21, 799, 799, 79, 79, 4610061469538370790, 21, 21, 0, 21, 21, 79, 21, 21, 79, 179, 179, 21, 21, 79, 3940657210141452386, 3895621222499416362, 21, 21, 79, 0, 4607760396529792794, 4610469762282035270, 79, 79, 5, 5, 79, 79, 79, 21, 79, 799, 79, 21, 79, 21, 79, 5, 79, 5, 79, 21, 79, 79, 4609656871136372370, 21, 0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 21, 0, 179, 179, 179, 179, 21, 79, 179, 179, 179, 4318960500318712526, 4246903223554962182, 0, 3896563247708008958, 9, 4275106822357700614, 9, 179, 3841579025816806970, 799, 799, 79, 79, 21, 9, 9, 179, 9, 799, 9, 79, 79, 3985967141221869026, 4608078410360705030, 4608337971563139270, 0, 179, 179, 3652427447122307050, 21, 79, 21, 179, 21, 179, 3481290567094528330, 21, 79, 21, 179, 179, 179, 3949665116657952138, 79, 21, 179, 3386715154981546234, 179, 3296643282550581634, 3706470599701194610, 79, 3517319544049625178, 3598384320296413306, 0, 79, 3562355583264491650, 79, 799, 79, 21, 79, 79, 79, 3404729459252980210, 79, 799, 79, 79, 79, 79, 179, 3260614879977015546, 799, 799, 79, 3598384671674984274, 79, 3449801291329914866, 179, 3170542638845282858, 79, 799, 79, 3422744080547694826, 79, 79, 4609499382562661942, 4400024650267182290, 0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 3967679377761617770] ++ tail) = some tail from by
      intro tail
      rfl) suffix11419
  | decide +kernel

theorem ok_root_3_8_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l suffix11420 = some suffix11434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11434
  | decide +kernel

theorem ok_root_3_8_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r suffix11434 = some suffix11453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r ([0, 17, 79, 79, 799, 79, 79, 79, 799, 79, 79, 79, 79, 3364185911218547330, 799, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11453
  | decide +kernel

theorem ok_root_3_8_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.l suffix11453 = some suffix11453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11453
  | decide +kernel

theorem ok_root_3_8_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.r suffix11453 = some suffix11454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.r ([3575854896102996558] ++ tail) = some tail from by
      intro tail
      rfl) suffix11454
  | decide +kernel

theorem ok_root_3_8_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.l suffix11454 = some suffix11459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.l ([0, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11459
  | decide +kernel

theorem ok_root_3_8_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.r suffix11459 = some suffix11468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11468
  | decide +kernel

theorem ok_root_3_8_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.l suffix11468 = some suffix11468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11468
  | decide +kernel

theorem ok_root_3_8_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.r suffix11468 = some suffix11469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.r ([4445005055004158190] ++ tail) = some tail from by
      intro tail
      rfl) suffix11469
  | decide +kernel

theorem ok_root_3_8_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.l suffix11469 = some suffix11492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11492
  | decide +kernel

theorem ok_root_3_8_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.r suffix11492 = some suffix11519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 799, 79, 79, 79, 79, 79, 79, 79, 3512088097007344946, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11519
  | decide +kernel

theorem ok_root_3_8_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.l suffix11519 = some suffix11520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.l ([1256367963818945090] ++ tail) = some tail from by
      intro tail
      rfl) suffix11520
  | decide +kernel

theorem ok_root_3_8_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.r suffix11520 = some suffix11521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.r ([3611883435569802766] ++ tail) = some tail from by
      intro tail
      rfl) suffix11521
  | decide +kernel

theorem ok_root_3_8_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.l suffix11521 = some suffix11543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11543
  | decide +kernel

theorem ok_root_3_8_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.r suffix11543 = some suffix11573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11573
  | decide +kernel

theorem ok_root_3_8_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.l suffix11573 = some suffix11574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.l ([3499288119274065106] ++ tail) = some tail from by
      intro tail
      rfl) suffix11574
  | decide +kernel

theorem ok_root_3_8_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.r suffix11574 = some suffix11575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.r ([4611514778300013690] ++ tail) = some tail from by
      intro tail
      rfl) suffix11575
  | decide +kernel

theorem ok_root_3_8_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l suffix11575 = some suffix11594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l ([0, 17, 79, 79, 79, 79, 17, 79, 79, 79, 17, 9, 79, 9, 79, 9, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11594
  | decide +kernel

theorem ok_root_3_8_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r suffix11594 = some suffix11614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r ([0, 9, 9, 79, 79, 79, 79, 9, 799, 79, 79, 79, 79, 9, 79, 799, 9, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix11614
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
