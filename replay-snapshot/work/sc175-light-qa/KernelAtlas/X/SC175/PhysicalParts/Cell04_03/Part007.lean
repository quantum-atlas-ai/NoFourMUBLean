import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.r suffix8930 = some suffix8939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.r ([0, 7356772640676902, 7356721394609026, 1106915584465391198, 728859583680278166, 422013393339059162, 25837496762895330, 1823067175953509526, 1652150318208674998] ++ tail) = some tail from by
      intro tail
      rfl) suffix8939
  | decide +kernel

theorem ok_root_10_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.l suffix8939 = some suffix9088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.l ([0, 3417106840110403582, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 2958280861110660894, 4295330140659342718, 3891840261679366142, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 3466870118445092710, 4276625249644886970, 3556890480586591646, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 3165438038718614886, 4610925376565337342, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 3746217024156052918, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 3926730213229162030, 4610094017513585586, 4610226045076388626, 4358591641448832086] ++ tail) = some tail from by
      intro tail
      rfl) suffix9088
  | decide +kernel

theorem ok_root_10_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.r suffix9088 = some suffix9089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.r ([3548146300834884814] ++ tail) = some tail from by
      intro tail
      rfl) suffix9089
  | decide +kernel

theorem ok_root_10_1_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l suffix9090 = some suffix9121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 647, 647, 467, 647, 467, 467, 455, 455, 467, 467, 647, 647, 467, 467, 467, 647, 467, 467, 467, 647, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix9121
  | decide +kernel

theorem ok_root_10_1_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r suffix9121 = some suffix9122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r ([3012710921522933670] ++ tail) = some tail from by
      intro tail
      rfl) suffix9122
  | decide +kernel

theorem ok_root_10_1_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l suffix9122 = some suffix9152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 647, 647, 455, 455, 455, 455, 455, 455, 455, 455, 647, 647, 647, 647, 647, 647, 647, 455, 455, 455, 455, 647, 647, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix9152
  | decide +kernel

theorem ok_root_10_1_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r suffix9152 = some suffix9153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r ([3030918834338602822] ++ tail) = some tail from by
      intro tail
      rfl) suffix9153
  | decide +kernel

theorem ok_root_10_1_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l suffix9153 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l ([4421650832794098958] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_10_1_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r suffix9154 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_10_1_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l suffix9154 = some suffix9155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l ([4187402474908294106] ++ tail) = some tail from by
      intro tail
      rfl) suffix9155
  | decide +kernel

theorem ok_root_10_1_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r suffix9155 = some suffix9155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9155
  | decide +kernel

theorem ok_root_10_1_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l suffix9155 = some suffix9188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 455, 455, 467, 467, 647, 4169502030026833238, 467, 839, 455, 455, 467, 839, 839, 455, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 455, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix9188
  | decide +kernel

theorem ok_root_10_1_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r suffix9188 = some suffix9216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 3102765124516986878, 455, 2832619781705695230, 3926589124609842782, 3971669101377904222, 839, 3345871260173049854, 455, 3282882489580560382, 839, 4115309301051432150, 13, 467, 2886566357649911654, 3193039487182258174, 2877620731046256510, 467, 4088912225123974790, 3936071312300392334, 839, 3391056892880781310, 839, 3373104101407268862, 467, 4034596350892490206, 839, 4070669128410004958] ++ tail) = some tail from by
      intro tail
      rfl) suffix9216
  | decide +kernel

theorem ok_root_10_1_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l suffix9216 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_10_1_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r suffix9249 = some suffix9280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 3981151289081036686, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix9280
  | decide +kernel

theorem ok_root_10_1_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l suffix9280 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l ([4375941936126032722] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_10_1_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r suffix9281 = some suffix9282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r ([4007051386373798942] ++ tail) = some tail from by
      intro tail
      rfl) suffix9282
  | decide +kernel

theorem ok_root_10_1_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l suffix9282 = some suffix9283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l ([4520312211058506482] ++ tail) = some tail from by
      intro tail
      rfl) suffix9283
  | decide +kernel

theorem ok_root_10_1_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r suffix9283 = some suffix9284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r ([4115291709209246690] ++ tail) = some tail from by
      intro tail
      rfl) suffix9284
  | decide +kernel

theorem ok_root_10_1_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l suffix9284 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_10_1_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r suffix9317 = some suffix9318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r ([3318912119445839294] ++ tail) = some tail from by
      intro tail
      rfl) suffix9318
  | decide +kernel

theorem ok_root_10_1_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l suffix9318 = some suffix9349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix9349
  | decide +kernel

theorem ok_root_10_1_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r suffix9349 = some suffix9350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r ([3463264733506313622] ++ tail) = some tail from by
      intro tail
      rfl) suffix9350
  | decide +kernel

theorem ok_root_10_1_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l suffix9350 = some suffix9351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l ([4448778455886076898] ++ tail) = some tail from by
      intro tail
      rfl) suffix9351
  | decide +kernel

theorem ok_root_10_1_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r suffix9351 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r ([4512558487418445302] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_10_1_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l suffix9352 = some suffix9353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l ([4205461248852105946] ++ tail) = some tail from by
      intro tail
      rfl) suffix9353
  | decide +kernel

theorem ok_root_10_1_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r suffix9353 = some suffix9354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r ([4251051037529480326] ++ tail) = some tail from by
      intro tail
      rfl) suffix9354
  | decide +kernel

theorem ok_root_10_1_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l suffix9354 = some suffix9387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix9387
  | decide +kernel

theorem ok_root_10_1_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r suffix9387 = some suffix9420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 467, 2904545717816209126, 467, 2922630459299970822, 467, 3936141766734249878, 467, 3963163381770510198, 467, 3418166614632947638, 627, 3436242585835421622, 467, 4142867459697196582, 467, 4187938640401587734, 467, 9, 467, 2976656157131628190, 467, 467, 467, 3954156337084260134, 467, 627, 467, 627, 467, 467, 467, 4323231346974686798] ++ tail) = some tail from by
      intro tail
      rfl) suffix9420
  | decide +kernel

theorem ok_root_10_1_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l suffix9420 = some suffix9453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l ([0, 647, 647, 455, 455, 467, 647, 647, 455, 627, 455, 455, 455, 647, 647, 455, 455, 467, 627, 647, 647, 467, 467, 647, 647, 627, 627, 627, 627, 467, 467, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix9453
  | decide +kernel

theorem ok_root_10_1_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r suffix9453 = some suffix9486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r ([0, 647, 2958738395386224430, 455, 455, 647, 4008199395316260694, 455, 4053235400255291198, 455, 3436242628877287302, 455, 455, 4430886730190658806, 4242017020352331278, 455, 455, 3409221314564087510, 3048801660560039622, 647, 3120938367895420662, 647, 4017206731967987462, 647, 4098271516754484974, 627, 627, 627, 3530818375737876182, 627, 4386299334027673142, 647, 4350191483974852054] ++ tail) = some tail from by
      intro tail
      rfl) suffix9486
  | decide +kernel

theorem ok_root_10_1_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l suffix9486 = some suffix9487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l ([4610402078823774834] ++ tail) = some tail from by
      intro tail
      rfl) suffix9487
  | decide +kernel

theorem ok_root_10_1_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r suffix9487 = some suffix9488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r ([4466827566321622018] ++ tail) = some tail from by
      intro tail
      rfl) suffix9488
  | decide +kernel

theorem ok_root_10_1_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l suffix9488 = some suffix9489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l ([4529451832484829650] ++ tail) = some tail from by
      intro tail
      rfl) suffix9489
  | decide +kernel

theorem ok_root_10_1_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r suffix9489 = some suffix9490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r ([4575045933359700890] ++ tail) = some tail from by
      intro tail
      rfl) suffix9490
  | decide +kernel

theorem ok_root_10_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.l suffix9089 = some suffix9490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.l suffix9090 = some suffix9490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_10_1_11_b22_b0
            · exact ok_root_10_1_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
            · exact ok_root_10_1_11_b22_b2
            · exact ok_root_10_1_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_10_1_11_b22_b4
            · exact ok_root_10_1_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_10_1_11_b22_b6
            · exact ok_root_10_1_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
            · exact ok_root_10_1_11_b22_b8
            · exact ok_root_10_1_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_10_1_11_b22_b10
            · exact ok_root_10_1_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_10_1_11_b22_b12
            · exact ok_root_10_1_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9283)
            · exact ok_root_10_1_11_b22_b14
            · exact ok_root_10_1_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_10_1_11_b22_b16
            · exact ok_root_10_1_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
            · exact ok_root_10_1_11_b22_b18
            · exact ok_root_10_1_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_10_1_11_b22_b20
            · exact ok_root_10_1_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_10_1_11_b22_b22
            · exact ok_root_10_1_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_10_1_11_b22_b24
            · exact ok_root_10_1_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9453)
            · exact ok_root_10_1_11_b22_b26
            · exact ok_root_10_1_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9487)
            · exact ok_root_10_1_11_b22_b28
            · exact ok_root_10_1_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
            · exact ok_root_10_1_11_b22_b30
            · exact ok_root_10_1_11_b22_b31

theorem ok_root_10_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.r suffix9490 = some suffix9497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.r ([0, 3156763892912508926, 3111982957717331958, 3445056408441179678, 3503796674894798318, 4169836281012583646, 4278028225382538406] ++ tail) = some tail from by
      intro tail
      rfl) suffix9497
  | decide +kernel

theorem ok_root_10_1_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l suffix9498 = some suffix9499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9499
  | decide +kernel

theorem ok_root_10_1_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r suffix9499 = some suffix9499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9499
  | decide +kernel

theorem ok_root_10_1_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l suffix9499 = some suffix9519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9519
  | decide +kernel

theorem ok_root_10_1_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r suffix9519 = some suffix9527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r ([0, 839, 6934925667310226, 1131, 839, 839, 7066901237832362, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9527
  | decide +kernel

theorem ok_root_10_1_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l suffix9527 = some suffix9534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l ([0, 839, 839, 839, 839, 467, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9534
  | decide +kernel

theorem ok_root_10_1_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r suffix9534 = some suffix9535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r ([1713409518567309310] ++ tail) = some tail from by
      intro tail
      rfl) suffix9535
  | decide +kernel

theorem ok_root_10_1_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l suffix9535 = some suffix9568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 627, 627, 627, 627, 467, 839, 467, 627, 627, 839, 627, 627, 839, 839, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9568
  | decide +kernel

theorem ok_root_10_1_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r suffix9568 = some suffix9589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r ([0, 839, 839, 7444655959465310, 839, 839, 839, 839, 839, 839, 839, 1988621381373262434, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9589
  | decide +kernel

theorem ok_root_10_1_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l suffix9589 = some suffix9589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9589
  | decide +kernel

theorem ok_root_10_1_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r suffix9589 = some suffix9589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9589
  | decide +kernel

theorem ok_root_10_1_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l suffix9589 = some suffix9591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l ([0, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9591
  | decide +kernel

theorem ok_root_10_1_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r suffix9591 = some suffix9592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9592
  | decide +kernel

theorem ok_root_10_1_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l suffix9592 = some suffix9592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9592
  | decide +kernel

theorem ok_root_10_1_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r suffix9592 = some suffix9592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9592
  | decide +kernel

theorem ok_root_10_1_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l suffix9592 = some suffix9601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l ([0, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9601
  | decide +kernel

theorem ok_root_10_1_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r suffix9601 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r ([0, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_10_1_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l suffix9604 = some suffix9607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l ([0, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9607
  | decide +kernel

theorem ok_root_10_1_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r suffix9607 = some suffix9608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r ([2452009298499204858] ++ tail) = some tail from by
      intro tail
      rfl) suffix9608
  | decide +kernel

theorem ok_root_10_1_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l suffix9608 = some suffix9636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9636
  | decide +kernel

theorem ok_root_10_1_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r suffix9636 = some suffix9650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r ([0, 627, 627, 627, 7216468960844490, 627, 5, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9650
  | decide +kernel

theorem ok_root_10_1_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l suffix9650 = some suffix9661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l ([0, 627, 627, 467, 839, 839, 627, 627, 467, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9661
  | decide +kernel

theorem ok_root_10_1_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r suffix9661 = some suffix9662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9662
  | decide +kernel

theorem ok_root_10_1_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l suffix9662 = some suffix9695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l ([0, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9695
  | decide +kernel

theorem ok_root_10_1_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r suffix9695 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r ([0, 627, 746307476003671174, 627, 566181177584241798, 627, 839, 627, 839, 627, 627, 1423, 839, 627, 839, 627, 9, 627, 627, 627, 2435723344236735838, 627, 627, 627, 627, 627, 627, 3186174343344289850, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_10_1_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_10_1_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_10_1_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l suffix9725 = some suffix9726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l ([924037936930877886] ++ tail) = some tail from by
      intro tail
      rfl) suffix9726
  | decide +kernel

theorem ok_root_10_1_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r suffix9726 = some suffix9727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9727
  | decide +kernel

theorem ok_root_10_1_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l suffix9727 = some suffix9728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l ([3589375331766079822] ++ tail) = some tail from by
      intro tail
      rfl) suffix9728
  | decide +kernel

theorem ok_root_10_1_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r suffix9728 = some suffix9728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9728
  | decide +kernel

theorem ok_root_10_1_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l suffix9728 = some suffix9744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l ([0, 627, 627, 627, 839, 627, 627, 839, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9744
  | decide +kernel

theorem ok_root_10_1_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r suffix9744 = some suffix9755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r ([0, 627, 1423, 627, 839, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9755
  | decide +kernel

theorem ok_root_10_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.l suffix9497 = some suffix9755 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.l suffix9498 = some suffix9755
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
            · exact ok_root_10_1_11_b24_b0
            · exact ok_root_10_1_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_10_1_11_b24_b2
            · exact ok_root_10_1_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
            · exact ok_root_10_1_11_b24_b4
            · exact ok_root_10_1_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
            · exact ok_root_10_1_11_b24_b6
            · exact ok_root_10_1_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
            · exact ok_root_10_1_11_b24_b8
            · exact ok_root_10_1_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
            · exact ok_root_10_1_11_b24_b10
            · exact ok_root_10_1_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
            · exact ok_root_10_1_11_b24_b12
            · exact ok_root_10_1_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9601)
            · exact ok_root_10_1_11_b24_b14
            · exact ok_root_10_1_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
            · exact ok_root_10_1_11_b24_b16
            · exact ok_root_10_1_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
            · exact ok_root_10_1_11_b24_b18
            · exact ok_root_10_1_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9661)
            · exact ok_root_10_1_11_b24_b20
            · exact ok_root_10_1_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9695)
            · exact ok_root_10_1_11_b24_b22
            · exact ok_root_10_1_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
            · exact ok_root_10_1_11_b24_b24
            · exact ok_root_10_1_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
            · exact ok_root_10_1_11_b24_b26
            · exact ok_root_10_1_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
            · exact ok_root_10_1_11_b24_b28
            · exact ok_root_10_1_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
            · exact ok_root_10_1_11_b24_b30
            · exact ok_root_10_1_11_b24_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
