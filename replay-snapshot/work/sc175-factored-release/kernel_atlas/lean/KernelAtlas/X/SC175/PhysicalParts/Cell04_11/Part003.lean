import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_11.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.l suffix3885 = some suffix4007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.l ([0, 4607479642588955102, 4608041991473610902, 4571160814808695542, 4607620199655252406, 4608252719966888270, 4607277358235763566, 4607787016411259494, 1, 1, 1, 4446009504867680262, 1, 4607673061919957310, 4608191507581804574, 4382009811090400378, 4607488336205976286, 4183851487301232010, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4580791730253255670, 4300944906078082554, 4607312431407699170, 4607348199216865622, 2799474130877009926, 4454067602156430086, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4607602822393258526, 4608318879768764566, 4607224865002808150, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4007
  | decide +kernel

theorem ok_root_8_7_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix4008 = some suffix4009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l ([4320642047399813126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4009
  | decide +kernel

theorem ok_root_8_7_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix4009 = some suffix4010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r ([3880185605063598086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4010
  | decide +kernel

theorem ok_root_8_7_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix4010 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 223, 511, 223, 511, 1, 511, 511, 511, 223, 511, 223, 511, 4608111990900646550, 511, 511, 511, 223, 223, 223, 223, 223, 511, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_8_7_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix4043 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_8_7_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix4076 = some suffix4077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l ([4564011769720111110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4077
  | decide +kernel

theorem ok_root_8_7_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix4077 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r ([3844288483185336662] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_8_7_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix4078 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l ([4608459101777486086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_8_7_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix4079 = some suffix4080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r ([4375264724621877254] ++ tail) = some tail from by
      intro tail
      rfl) suffix4080
  | decide +kernel

theorem ok_root_8_7_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix4080 = some suffix4081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4081
  | decide +kernel

theorem ok_root_8_7_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix4081 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_8_7_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix4082 = some suffix4083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l ([4050444245275295750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4083
  | decide +kernel

theorem ok_root_8_7_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix4083 = some suffix4084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r ([3645884881833836550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4084
  | decide +kernel

theorem ok_root_8_7_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix4084 = some suffix4085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4085
  | decide +kernel

theorem ok_root_8_7_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix4085 = some suffix4086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r ([3718407741638295558] ++ tail) = some tail from by
      intro tail
      rfl) suffix4086
  | decide +kernel

theorem ok_root_8_7_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix4086 = some suffix4087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l ([4248681356003221510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4087
  | decide +kernel

theorem ok_root_8_7_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix4087 = some suffix4088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r ([3889157920124395526] ++ tail) = some tail from by
      intro tail
      rfl) suffix4088
  | decide +kernel

theorem ok_root_8_7_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix4088 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l ([0, 9, 9, 223, 855, 9, 9, 223, 1, 223, 223, 9, 223, 4437875675572617718, 9, 9, 223, 855, 9, 9, 223, 9, 223, 223, 9, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_8_7_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix4115 = some suffix4134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r ([0, 9, 855, 9, 9, 9, 9, 855, 855, 3781114943258854094, 9, 855, 855, 9, 9, 855, 855, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4134
  | decide +kernel

theorem ok_root_8_7_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix4134 = some suffix4167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 855, 223, 511, 223, 4536313379648865150, 223, 511, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 855, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4167
  | decide +kernel

theorem ok_root_8_7_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix4167 = some suffix4200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r ([0, 855, 855, 511, 511, 9, 9, 511, 511, 855, 855, 511, 511, 4168099176164164046, 511, 511, 511, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855, 223, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4200
  | decide +kernel

theorem ok_root_8_7_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix4200 = some suffix4201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l ([3906451495067878426] ++ tail) = some tail from by
      intro tail
      rfl) suffix4201
  | decide +kernel

theorem ok_root_8_7_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix4201 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r ([3173480871778247850] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_7_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix4202 = some suffix4232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l ([0, 4607971176521610362, 9, 4607698875393717458, 4608129291581846586, 9, 4607813001465828674, 9, 223, 4545680823580811918, 223, 223, 4608296254031709110, 9, 4607988820062938122, 4608467567501321054, 9, 9, 4607364838942045898, 4103761592565790458, 4409522899938129746, 9, 223, 223, 223, 223, 4346982154564670962, 9, 223, 4149100676091926034] ++ tail) = some tail from by
      intro tail
      rfl) suffix4232
  | decide +kernel

theorem ok_root_8_7_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix4232 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r ([0, 9, 9, 511, 511, 9, 511, 4051049549137584862, 3308553641490506794, 511, 511, 9, 9, 511, 511, 9, 9, 3519141892753815394, 9, 9, 9, 3407158179653584362, 9, 3627421505799804386, 511, 9, 9, 3609477390135072338, 3029321668877190858] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

theorem ok_root_8_7_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix4261 = some suffix4287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l ([0, 223, 1, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1, 223, 223, 223, 1, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4287
  | decide +kernel

theorem ok_root_8_7_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix4287 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r ([1282929653306032134] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

theorem ok_root_8_7_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix4288 = some suffix4321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4321
  | decide +kernel

theorem ok_root_8_7_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix4321 = some suffix4354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r ([0, 223, 855, 223, 511, 223, 3137733514622362270, 223, 511, 223, 855, 223, 511, 223, 3056901817493225870, 223, 511, 223, 855, 223, 855, 223, 855, 223, 511, 223, 855, 223, 223, 223, 855, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4354
  | decide +kernel

theorem ok_root_8_7_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix4354 = some suffix4355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l ([4087122807658160174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4355
  | decide +kernel

theorem ok_root_8_7_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix4355 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r ([3065772677976441462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_8_7_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix4356 = some suffix4389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 4519080991605367190, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4389
  | decide +kernel

theorem ok_root_8_7_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix4389 = some suffix4422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r ([0, 3970274923559117206, 3227673565891642182, 223, 511, 3853190129348690598, 3254624794961847270, 511, 511, 223, 3155809485640532574, 223, 511, 3727335630093771182, 3191732729635291918, 223, 511, 223, 2588443893823325626, 223, 511, 3425488902404121842, 2768438345420482042, 223, 2939451986117526938, 223, 2480590598904841386, 223, 223, 223, 2678546672503620874, 223, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix4422
  | decide +kernel

theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.r suffix4007 = some suffix4422 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.r suffix4008 = some suffix4422
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_8_7_8_b29_b0
            · exact ok_root_8_7_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_8_7_8_b29_b2
            · exact ok_root_8_7_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_8_7_8_b29_b4
            · exact ok_root_8_7_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_8_7_8_b29_b6
            · exact ok_root_8_7_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_8_7_8_b29_b8
            · exact ok_root_8_7_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_8_7_8_b29_b10
            · exact ok_root_8_7_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4085)
            · exact ok_root_8_7_8_b29_b12
            · exact ok_root_8_7_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
            · exact ok_root_8_7_8_b29_b14
            · exact ok_root_8_7_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
            · exact ok_root_8_7_8_b29_b16
            · exact ok_root_8_7_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_8_7_8_b29_b18
            · exact ok_root_8_7_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_8_7_8_b29_b20
            · exact ok_root_8_7_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
            · exact ok_root_8_7_8_b29_b22
            · exact ok_root_8_7_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
            · exact ok_root_8_7_8_b29_b24
            · exact ok_root_8_7_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_8_7_8_b29_b26
            · exact ok_root_8_7_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
            · exact ok_root_8_7_8_b29_b28
            · exact ok_root_8_7_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4389)
            · exact ok_root_8_7_8_b29_b30
            · exact ok_root_8_7_8_b29_b31

theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.l suffix4422 = some suffix4518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.l ([0, 4282930584396481658, 4607189594551419622, 4057750697282381234, 4219880258123154650, 4363995231886525634, 4607321269922743174, 4120800980605920754, 4318959269838390562, 4607198630768730622, 4607585375435981014, 4553146750514553470, 4607303926471926382, 4607716982150742390, 4391016983867335686, 4607260005951873750, 4003707562084402802, 4138815499533608394, 3859592416756975410, 3895621256742364922, 4093779426017404610, 4309952053793216042, 3931649907933554546, 4021721866230171450, 4210873273516074138, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4012714941224920538, 4084772625373357378, 4336973840096183506, 0, 223, 223, 223, 223, 223, 223, 4535131897425577154, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4111793944367015418, 4255909106740168034] ++ tail) = some tail from by
      intro tail
      rfl) suffix4518
  | decide +kernel

theorem ok_root_8_7_8_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix4519 = some suffix4552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 223, 223, 223, 511, 223, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4552
  | decide +kernel

theorem ok_root_8_7_8_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix4552 = some suffix4585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4585
  | decide +kernel

theorem ok_root_8_7_8_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix4585 = some suffix4586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l ([4472081751407084390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4586
  | decide +kernel

theorem ok_root_8_7_8_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix4586 = some suffix4619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4619
  | decide +kernel

theorem ok_root_8_7_8_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix4619 = some suffix4620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l ([4607874831270765134] ++ tail) = some tail from by
      intro tail
      rfl) suffix4620
  | decide +kernel

theorem ok_root_8_7_8_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix4620 = some suffix4653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4653
  | decide +kernel

theorem ok_root_8_7_8_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix4653 = some suffix4654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l ([4607259748651893710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4654
  | decide +kernel

theorem ok_root_8_7_8_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix4654 = some suffix4687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4687
  | decide +kernel

theorem ok_root_8_7_8_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix4687 = some suffix4720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 1, 511, 223, 511, 511, 511, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4720
  | decide +kernel

theorem ok_root_8_7_8_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix4720 = some suffix4753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4753
  | decide +kernel

theorem ok_root_8_7_8_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix4753 = some suffix4754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l ([4607532804566835414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4754
  | decide +kernel

theorem ok_root_8_7_8_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix4754 = some suffix4787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4787
  | decide +kernel

theorem ok_root_8_7_8_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix4787 = some suffix4788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l ([4608296948920016902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4788
  | decide +kernel

theorem ok_root_8_7_8_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix4788 = some suffix4821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4821
  | decide +kernel

theorem ok_root_8_7_8_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix4821 = some suffix4822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l ([4607699458441052574] ++ tail) = some tail from by
      intro tail
      rfl) suffix4822
  | decide +kernel

theorem ok_root_8_7_8_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix4822 = some suffix4855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4855
  | decide +kernel

theorem ok_root_8_7_8_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix4855 = some suffix4888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 511, 4327966589293282722, 511, 223, 511, 4445059982325605810, 511, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 3985693215172843426, 855, 223, 855, 4120800998141491106, 4183851264410867690, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix4888
  | decide +kernel

theorem ok_root_8_7_8_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix4888 = some suffix4921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4921
  | decide +kernel

theorem ok_root_8_7_8_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix4921 = some suffix4954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l ([0, 4093779614551680642, 511, 17, 3859592695585941346, 4201865825504953994, 511, 17, 511, 4201866091239843194, 511, 3985693467796604530, 511, 4327966649230075250, 511, 4102786856580105818, 511, 3796542206640228418, 3670441537332787426, 17, 3472283359534745994, 3931650002489604138, 3895621214194555050, 3778527760944732330, 3670441460090378570, 223, 855, 3679448864891873314, 3490297937997088954, 223, 511, 3823563821399984114, 3733491957626021986] ++ tail) = some tail from by
      intro tail
      rfl) suffix4954
  | decide +kernel

theorem ok_root_8_7_8_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix4954 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2954369848744803210, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_7_8_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix4987 = some suffix5020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l ([0, 4607417752428148034, 511, 4553146193270470106, 511, 4607523108168652202, 4607918417260516658, 4607241985211463202, 511, 223, 223, 223, 511, 4607698935338919034, 511, 4607409024870245626, 511, 4490095704391669562, 4355409455924582226, 4237894399751149506, 4391016547041302514, 4607206663861114770, 4193587500666779570, 4354987818540644354, 4364214559729260594, 223, 223, 223, 223, 223, 4418776114919896634, 4490095755696674522, 4607373660679165610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5020
  | decide +kernel

theorem ok_root_8_7_8_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix5020 = some suffix5053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 3671956661641525234, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix5053
  | decide +kernel

theorem ok_root_8_7_8_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix5053 = some suffix5086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l ([0, 4300944862935541410, 511, 4084772269552928594, 511, 4382009501852432090, 511, 1407, 1407, 4436052843020240258, 511, 4201865868287026778, 511, 1407, 511, 1407, 511, 4039736230593378362, 4075764941964343458, 3877606798379522226, 3832570827984443698, 4138815276609673322, 1407, 3958671463045265618, 1407, 4129808240140621650, 511, 3949664426592937954, 3922642854648707122, 4246901641754482538, 1407, 4048743446856234994, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix5086
  | decide +kernel

theorem ok_root_8_7_8_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix5086 = some suffix5119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix5119
  | decide +kernel

theorem ok_root_8_7_8_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix5119 = some suffix5152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5152
  | decide +kernel

theorem ok_root_8_7_8_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix5152 = some suffix5185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r ([0, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 223, 223, 511, 223, 511, 223, 511, 223, 223, 223, 511, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5185
  | decide +kernel

theorem ok_root_8_7_8_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix5185 = some suffix5218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l ([0, 223, 223, 4093779995940521306, 511, 223, 223, 4228887723196204346, 511, 223, 223, 4264916987469775838, 4336974898769547950, 223, 223, 223, 511, 223, 223, 3724485041151952714, 3517319827207284650, 223, 223, 223, 3814556922290046778, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5218
  | decide +kernel

theorem ok_root_8_7_8_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix5218 = some suffix5251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 223, 223, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix5251
  | decide +kernel

theorem ok_root_8_7_8_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix5251 = some suffix5284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5284
  | decide +kernel

theorem ok_root_8_7_8_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix5284 = some suffix5317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r ([0, 223, 511, 223, 511, 511, 511, 511, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 511, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5317
  | decide +kernel

theorem ok_root_8_7_8_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix5317 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l ([0, 223, 223, 4345981090521630002, 511, 4607312533736907874, 511, 4445060085065442626, 511, 223, 223, 4544139534004216758, 511, 223, 223, 4607242439418037206, 511, 223, 223, 4048743669700151026, 511, 223, 223, 4165837054171891442, 1407, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_7_8_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix5350 = some suffix5383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 223, 511, 511, 511, 511, 511, 511, 511, 223, 511, 511, 511, 511, 511, 511, 511, 223, 223, 223, 511, 223, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix5383
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
