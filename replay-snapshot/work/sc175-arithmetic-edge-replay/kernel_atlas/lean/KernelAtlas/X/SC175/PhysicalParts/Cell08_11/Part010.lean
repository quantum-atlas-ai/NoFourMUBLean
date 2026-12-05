import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_11.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.r suffix13138 = some suffix13142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.r ([0, 500872230736596990, 725999263471742974, 132328430958690006] ++ tail) = some tail from by
      intro tail
      rfl) suffix13142
  | decide +kernel

theorem ok_root_10_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.l suffix13142 = some suffix13143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13143
  | decide +kernel

theorem ok_root_10_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.r suffix13143 = some suffix13143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13143
  | decide +kernel

theorem ok_root_10_6_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l suffix13144 = some suffix13177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 4240143057699214786, 4077679039576282810, 5, 5, 415, 415, 415, 415, 4095711073104041698, 727, 4068768597151848226, 3933326211144488946, 415, 415, 415, 415, 4303263889769895346, 727, 4276321413805118978, 4086791800344286978, 415, 415, 4393802083363460474, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13177
  | decide +kernel

theorem ok_root_10_6_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r suffix13177 = some suffix13203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 3960303819996272506, 5, 5, 415, 415, 415, 415, 727, 3797624254753675514, 5, 415, 415, 415, 415, 727, 727, 3951349397173835730, 415, 727, 415, 3770835753228048666] ++ tail) = some tail from by
      intro tail
      rfl) suffix13203
  | decide +kernel

theorem ok_root_10_6_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l suffix13203 = some suffix13204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l ([3718120573407074626] ++ tail) = some tail from by
      intro tail
      rfl) suffix13204
  | decide +kernel

theorem ok_root_10_6_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r suffix13204 = some suffix13205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r ([3460861164123068922] ++ tail) = some tail from by
      intro tail
      rfl) suffix13205
  | decide +kernel

theorem ok_root_10_6_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l suffix13205 = some suffix13238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13238
  | decide +kernel

theorem ok_root_10_6_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r suffix13238 = some suffix13271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13271
  | decide +kernel

theorem ok_root_10_6_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l suffix13271 = some suffix13272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l ([2215425036502913022] ++ tail) = some tail from by
      intro tail
      rfl) suffix13272
  | decide +kernel

theorem ok_root_10_6_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r suffix13272 = some suffix13288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13288
  | decide +kernel

theorem ok_root_10_6_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l suffix13288 = some suffix13289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l ([4088120232458065466] ++ tail) = some tail from by
      intro tail
      rfl) suffix13289
  | decide +kernel

theorem ok_root_10_6_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r suffix13289 = some suffix13310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r ([0, 4095755036473169530, 3978379799721678658, 4095975007325263410, 3915399790803818338, 4041993307088230042, 3861418107755042746, 4376060664301491142, 4087249428849628554, 4304064522596914290, 727, 4005392635668731746, 4113892597238339274, 727, 727, 4123146112615847594, 3906462917175810034, 727, 727, 4457472911304848434, 4123506915307165210] ++ tail) = some tail from by
      intro tail
      rfl) suffix13310
  | decide +kernel

theorem ok_root_10_6_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l suffix13310 = some suffix13311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l ([3953192176862631930] ++ tail) = some tail from by
      intro tail
      rfl) suffix13311
  | decide +kernel

theorem ok_root_10_6_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r suffix13311 = some suffix13312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r ([3502141507022887218] ++ tail) = some tail from by
      intro tail
      rfl) suffix13312
  | decide +kernel

theorem ok_root_10_6_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l suffix13312 = some suffix13345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 3300855935200305918, 1027, 1027, 1027, 1027, 1027, 727, 415, 3530346032214164470, 415, 415, 415, 415, 415, 1027, 727, 3192699003600716694, 3156679054214243334, 1027, 727, 1027, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix13345
  | decide +kernel

theorem ok_root_10_6_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r suffix13345 = some suffix13378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 3345901084048688102, 8914450316803694, 1027, 1027, 415, 1027, 415, 727, 415, 415, 415, 415, 415, 415, 727, 727, 1027, 265324899206479870, 727, 727, 1027, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13378
  | decide +kernel

theorem ok_root_10_6_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l suffix13378 = some suffix13379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l ([1927538472169335714] ++ tail) = some tail from by
      intro tail
      rfl) suffix13379
  | decide +kernel

theorem ok_root_10_6_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r suffix13379 = some suffix13380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r ([986035775164678142] ++ tail) = some tail from by
      intro tail
      rfl) suffix13380
  | decide +kernel

theorem ok_root_10_6_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l suffix13380 = some suffix13406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l ([0, 727, 727, 3960347834586241034, 727, 727, 1399, 727, 727, 727, 4140887832392636170, 727, 727, 1399, 727, 727, 727, 727, 727, 1399, 727, 727, 727, 727, 9, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13406
  | decide +kernel

theorem ok_root_10_6_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r suffix13406 = some suffix13430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r ([0, 727, 727, 727, 727, 727, 727, 727, 727, 3987378228443486194, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13430
  | decide +kernel

theorem ok_root_10_6_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l suffix13430 = some suffix13431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l ([3979514043244223098] ++ tail) = some tail from by
      intro tail
      rfl) suffix13431
  | decide +kernel

theorem ok_root_10_6_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r suffix13431 = some suffix13432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r ([3609444715495168842] ++ tail) = some tail from by
      intro tail
      rfl) suffix13432
  | decide +kernel

theorem ok_root_10_6_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l suffix13432 = some suffix13465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 727, 415, 1399, 415, 415, 415, 415, 415, 727, 727, 1399, 727, 727, 727, 1399, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13465
  | decide +kernel

theorem ok_root_10_6_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r suffix13465 = some suffix13498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 415, 415, 415, 415, 415, 415, 727, 727, 727, 727, 727, 727, 415, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13498
  | decide +kernel

theorem ok_root_10_6_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l suffix13498 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l ([2679233846592450062] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_10_6_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r suffix13499 = some suffix13514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r ([0, 415, 415, 415, 1903006087843373054, 415, 415, 415, 1, 1685780752435785726, 727, 727, 727, 727, 1453576419105435646] ++ tail) = some tail from by
      intro tail
      rfl) suffix13514
  | decide +kernel

theorem ok_root_10_6_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l suffix13514 = some suffix13515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l ([3781795785911023466] ++ tail) = some tail from by
      intro tail
      rfl) suffix13515
  | decide +kernel

theorem ok_root_10_6_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r suffix13515 = some suffix13536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r ([0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13536
  | decide +kernel

theorem ok_root_10_6_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l suffix13536 = some suffix13537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l ([3574748550875928770] ++ tail) = some tail from by
      intro tail
      rfl) suffix13537
  | decide +kernel

theorem ok_root_10_6_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r suffix13537 = some suffix13538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r ([3790679796946574018] ++ tail) = some tail from by
      intro tail
      rfl) suffix13538
  | decide +kernel

theorem ok_root_10_6_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l suffix13538 = some suffix13569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l ([0, 727, 727, 1399, 727, 727, 727, 1399, 415, 727, 727, 9, 727, 727, 727, 1027, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1399, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13569
  | decide +kernel

theorem ok_root_10_6_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r suffix13569 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r ([0, 727, 727, 727, 727, 415, 727, 415, 415, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_10_6_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l suffix13602 = some suffix13603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l ([2382023385315199450] ++ tail) = some tail from by
      intro tail
      rfl) suffix13603
  | decide +kernel

theorem ok_root_10_6_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r suffix13603 = some suffix13604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r ([1800285359860449278] ++ tail) = some tail from by
      intro tail
      rfl) suffix13604
  | decide +kernel

theorem ok_root_10_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.l suffix13143 = some suffix13604 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.l suffix13144 = some suffix13604
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13380)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_10_6_7_b24_b0
            · exact ok_root_10_6_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
            · exact ok_root_10_6_7_b24_b2
            · exact ok_root_10_6_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
            · exact ok_root_10_6_7_b24_b4
            · exact ok_root_10_6_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13272)
            · exact ok_root_10_6_7_b24_b6
            · exact ok_root_10_6_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13289)
            · exact ok_root_10_6_7_b24_b8
            · exact ok_root_10_6_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
            · exact ok_root_10_6_7_b24_b10
            · exact ok_root_10_6_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13345)
            · exact ok_root_10_6_7_b24_b12
            · exact ok_root_10_6_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13379)
            · exact ok_root_10_6_7_b24_b14
            · exact ok_root_10_6_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13514)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13406)
            · exact ok_root_10_6_7_b24_b16
            · exact ok_root_10_6_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13431)
            · exact ok_root_10_6_7_b24_b18
            · exact ok_root_10_6_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13465)
            · exact ok_root_10_6_7_b24_b20
            · exact ok_root_10_6_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13499)
            · exact ok_root_10_6_7_b24_b22
            · exact ok_root_10_6_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13515)
            · exact ok_root_10_6_7_b24_b24
            · exact ok_root_10_6_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13537)
            · exact ok_root_10_6_7_b24_b26
            · exact ok_root_10_6_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13569)
            · exact ok_root_10_6_7_b24_b28
            · exact ok_root_10_6_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
            · exact ok_root_10_6_7_b24_b30
            · exact ok_root_10_6_7_b24_b31

theorem ok_root_10_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.r suffix13604 = some suffix13709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.r ([0, 1366506888732610558, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 415, 415, 1378107322749521902, 415, 2001209984087744510, 624087010189225982, 3199898817939905026, 0, 7436523175968494, 358875095336439806, 415, 415, 7837032781520066, 1027, 21, 727, 285977745094795262, 817876995794423806, 727, 727, 415, 446987579546808318, 727, 2415639482393959426, 260038233285996542, 727, 21, 1027, 21, 6511448286596894, 692628297687773182, 1911090320306614270, 0, 727, 415, 415, 727, 727, 727, 727, 727, 415, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1621557364145811454, 1902112692841451518, 1425133470254866430, 1132131003852169214, 3344040376485813186, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 659432938145050622, 980537040428896254, 709371214667173886] ++ tail) = some tail from by
      intro tail
      rfl) suffix13709
  | decide +kernel

theorem ok_root_10_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.l suffix13709 = some suffix13710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.l ([2301336660895907726] ++ tail) = some tail from by
      intro tail
      rfl) suffix13710
  | decide +kernel

theorem ok_root_10_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.r suffix13710 = some suffix13711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.r ([1544019973582897150] ++ tail) = some tail from by
      intro tail
      rfl) suffix13711
  | decide +kernel

theorem ok_root_10_6_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l suffix13712 = some suffix13745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13745
  | decide +kernel

theorem ok_root_10_6_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r suffix13745 = some suffix13778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13778
  | decide +kernel

theorem ok_root_10_6_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l suffix13778 = some suffix13811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 666009452037535994, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13811
  | decide +kernel

theorem ok_root_10_6_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r suffix13811 = some suffix13833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13833
  | decide +kernel

theorem ok_root_10_6_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l suffix13833 = some suffix13834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l ([206184825034275538] ++ tail) = some tail from by
      intro tail
      rfl) suffix13834
  | decide +kernel

theorem ok_root_10_6_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r suffix13834 = some suffix13835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r ([7468156146416610] ++ tail) = some tail from by
      intro tail
      rfl) suffix13835
  | decide +kernel

theorem ok_root_10_6_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l suffix13835 = some suffix13836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l ([647519996221127458] ++ tail) = some tail from by
      intro tail
      rfl) suffix13836
  | decide +kernel

theorem ok_root_10_6_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r suffix13836 = some suffix13837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r ([223834185892764750] ++ tail) = some tail from by
      intro tail
      rfl) suffix13837
  | decide +kernel

theorem ok_root_10_6_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l suffix13837 = some suffix13869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 1027, 415, 1027, 1027, 1027, 415, 415, 415, 415, 1027, 415, 415, 415, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix13869
  | decide +kernel

theorem ok_root_10_6_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r suffix13869 = some suffix13902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 1027, 1027, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 727, 415, 415, 1027, 1027, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13902
  | decide +kernel

theorem ok_root_10_6_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l suffix13902 = some suffix13925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l ([0, 415, 415, 17, 415, 415, 415, 415, 1027, 1027, 415, 415, 17, 415, 17, 415, 17, 415, 17, 1027, 17, 1027, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix13925
  | decide +kernel

theorem ok_root_10_6_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r suffix13925 = some suffix13954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 17, 415, 415, 17, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 504390536413575258, 206677843617249722, 415, 415, 404677914886404330, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix13954
  | decide +kernel

theorem ok_root_10_6_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l suffix13954 = some suffix13955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l ([125525063926544706] ++ tail) = some tail from by
      intro tail
      rfl) suffix13955
  | decide +kernel

theorem ok_root_10_6_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r suffix13955 = some suffix13956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r ([7881975842757210] ++ tail) = some tail from by
      intro tail
      rfl) suffix13956
  | decide +kernel

theorem ok_root_10_6_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l suffix13956 = some suffix13957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l ([206782958839765602] ++ tail) = some tail from by
      intro tail
      rfl) suffix13957
  | decide +kernel

theorem ok_root_10_6_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r suffix13957 = some suffix13958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r ([8105863797349178] ++ tail) = some tail from by
      intro tail
      rfl) suffix13958
  | decide +kernel

theorem ok_root_10_6_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l suffix13958 = some suffix13991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 415, 727, 727, 779, 415, 779, 727, 779, 779, 727, 727, 1399, 727, 1027, 727, 1399, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix13991
  | decide +kernel

theorem ok_root_10_6_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r suffix13991 = some suffix14024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 415, 415, 727, 727, 415, 415, 727, 727, 415, 415, 727, 727, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix14024
  | decide +kernel

theorem ok_root_10_6_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l suffix14024 = some suffix14025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l ([2287362624827338750] ++ tail) = some tail from by
      intro tail
      rfl) suffix14025
  | decide +kernel

theorem ok_root_10_6_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r suffix14025 = some suffix14052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 646600805028846630, 415, 415, 710214149161475126, 415, 415, 539006994829089618, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix14052
  | decide +kernel

theorem ok_root_10_6_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l suffix14052 = some suffix14053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l ([566318863419775778] ++ tail) = some tail from by
      intro tail
      rfl) suffix14053
  | decide +kernel

theorem ok_root_10_6_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r suffix14053 = some suffix14054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r ([124508703477873806] ++ tail) = some tail from by
      intro tail
      rfl) suffix14054
  | decide +kernel

theorem ok_root_10_6_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l suffix14054 = some suffix14055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l ([908605629155277658] ++ tail) = some tail from by
      intro tail
      rfl) suffix14055
  | decide +kernel

theorem ok_root_10_6_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r suffix14055 = some suffix14056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r ([538963014355352678] ++ tail) = some tail from by
      intro tail
      rfl) suffix14056
  | decide +kernel

theorem ok_root_10_6_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l suffix14056 = some suffix14089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l ([0, 727, 415, 1027, 415, 1027, 727, 1027, 415, 1027, 727, 1027, 727, 1027, 727, 1027, 1027, 727, 727, 1399, 727, 1027, 727, 1399, 727, 727, 727, 1399, 727, 1027, 727, 1027, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix14089
  | decide +kernel

theorem ok_root_10_6_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r suffix14089 = some suffix14122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix14122
  | decide +kernel

theorem ok_root_10_6_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l suffix14122 = some suffix14123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l ([1959062651537255366] ++ tail) = some tail from by
      intro tail
      rfl) suffix14123
  | decide +kernel

theorem ok_root_10_6_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r suffix14123 = some suffix14124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r ([1044343881809293310] ++ tail) = some tail from by
      intro tail
      rfl) suffix14124
  | decide +kernel

theorem ok_root_10_6_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l suffix14124 = some suffix14125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l ([404677751602149834] ++ tail) = some tail from by
      intro tail
      rfl) suffix14125
  | decide +kernel

theorem ok_root_10_6_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r suffix14125 = some suffix14126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r ([7938832435510042] ++ tail) = some tail from by
      intro tail
      rfl) suffix14126
  | decide +kernel

theorem ok_root_10_6_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l suffix14126 = some suffix14127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l ([557896603822602938] ++ tail) = some tail from by
      intro tail
      rfl) suffix14127
  | decide +kernel

theorem ok_root_10_6_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r suffix14127 = some suffix14128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r ([116209589157845978] ++ tail) = some tail from by
      intro tail
      rfl) suffix14128
  | decide +kernel

theorem ok_root_10_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.l suffix13711 = some suffix14128 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.l suffix13712 = some suffix14128
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13958)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13745)
            · exact ok_root_10_6_7_b28_b0
            · exact ok_root_10_6_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13811)
            · exact ok_root_10_6_7_b28_b2
            · exact ok_root_10_6_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
            · exact ok_root_10_6_7_b28_b4
            · exact ok_root_10_6_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13836)
            · exact ok_root_10_6_7_b28_b6
            · exact ok_root_10_6_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13869)
            · exact ok_root_10_6_7_b28_b8
            · exact ok_root_10_6_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13925)
            · exact ok_root_10_6_7_b28_b10
            · exact ok_root_10_6_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13955)
            · exact ok_root_10_6_7_b28_b12
            · exact ok_root_10_6_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13957)
            · exact ok_root_10_6_7_b28_b14
            · exact ok_root_10_6_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14056)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13991)
            · exact ok_root_10_6_7_b28_b16
            · exact ok_root_10_6_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14025)
            · exact ok_root_10_6_7_b28_b18
            · exact ok_root_10_6_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14053)
            · exact ok_root_10_6_7_b28_b20
            · exact ok_root_10_6_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14055)
            · exact ok_root_10_6_7_b28_b22
            · exact ok_root_10_6_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14089)
            · exact ok_root_10_6_7_b28_b24
            · exact ok_root_10_6_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14123)
            · exact ok_root_10_6_7_b28_b26
            · exact ok_root_10_6_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14125)
            · exact ok_root_10_6_7_b28_b28
            · exact ok_root_10_6_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14127)
            · exact ok_root_10_6_7_b28_b30
            · exact ok_root_10_6_7_b28_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
