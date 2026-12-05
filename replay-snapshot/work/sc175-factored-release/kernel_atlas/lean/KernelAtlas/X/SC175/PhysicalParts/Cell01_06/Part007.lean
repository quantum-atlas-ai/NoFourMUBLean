import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.l suffix8643 = some suffix8785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.l ([0, 2765218252312714982, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2541085717607005686, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2765217861404233238, 2359893345537863270, 2756730733728792366, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 3341916628177656950, 3053448414252858614, 3333648815252052810, 0, 119, 119, 119, 119, 119, 119, 119, 119, 3707420578399918394, 119, 3851989013938313178, 539, 119, 119, 3869889114769725434, 119, 119, 119, 119, 119, 119, 119, 119, 119, 3607989388560046666, 539, 13, 539, 119, 3707297536151656802, 119, 2990397740196699254, 3459274684313639950, 3508312798861409498, 1972583889622052542, 2107816401271595006, 1369357342781788158, 2152727677031263734, 1729389955565367230, 2639116935162002742, 3008624288094756158, 2558052970311056870, 17, 2621102944079011142] ++ tail) = some tail from by
      intro tail
      rfl) suffix8785
  | decide +kernel

theorem ok_root_3_5_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix8786 = some suffix8819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8819
  | decide +kernel

theorem ok_root_3_5_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix8819 = some suffix8850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r ([0, 119, 5290961445257142, 119, 119, 119, 119, 119, 119, 119, 171, 119, 171, 119, 1059, 119, 119, 119, 119, 5555187506069270, 119, 119, 119, 119, 644125513826914302, 119, 212096437049147390, 119, 752106343211134974, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8850
  | decide +kernel

theorem ok_root_3_5_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix8850 = some suffix8883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8883
  | decide +kernel

theorem ok_root_3_5_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix8883 = some suffix8916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8916
  | decide +kernel

theorem ok_root_3_5_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix8916 = some suffix8945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8945
  | decide +kernel

theorem ok_root_3_5_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix8945 = some suffix8971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix8971
  | decide +kernel

theorem ok_root_3_5_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix8971 = some suffix9004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9004
  | decide +kernel

theorem ok_root_3_5_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9004 = some suffix9037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9037
  | decide +kernel

theorem ok_root_3_5_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9037 = some suffix9070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 171, 171, 119, 171, 119, 171, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2918339751671643302, 171, 539, 171, 17, 17, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9070
  | decide +kernel

theorem ok_root_3_5_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9070 = some suffix9103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r ([0, 171, 171, 119, 171, 119, 171, 119, 119, 171, 171, 171, 171, 171, 171, 119, 171, 171, 171, 119, 171, 119, 171, 119, 119, 171, 171, 171, 171, 171, 171, 119, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9103
  | decide +kernel

theorem ok_root_3_5_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9103 = some suffix9136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9136
  | decide +kernel

theorem ok_root_3_5_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9136 = some suffix9169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r ([0, 119, 171, 119, 171, 119, 119, 119, 119, 171, 171, 171, 171, 119, 171, 119, 119, 119, 171, 119, 171, 119, 119, 119, 119, 171, 171, 171, 171, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9169
  | decide +kernel

theorem ok_root_3_5_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9169 = some suffix9200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9200
  | decide +kernel

theorem ok_root_3_5_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9200 = some suffix9233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r ([0, 119, 1059, 119, 119, 119, 1059, 119, 119, 171, 171, 119, 171, 1059, 1059, 119, 119, 119, 1059, 119, 119, 119, 1059, 119, 119, 1059, 171, 119, 119, 1059, 1059, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9233
  | decide +kernel

theorem ok_root_3_5_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9233 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_3_5_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9266 = some suffix9299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9299
  | decide +kernel

theorem ok_root_3_5_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9299 = some suffix9300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l ([1333072210299850566] ++ tail) = some tail from by
      intro tail
      rfl) suffix9300
  | decide +kernel

theorem ok_root_3_5_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9300 = some suffix9301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r ([472919204864561150] ++ tail) = some tail from by
      intro tail
      rfl) suffix9301
  | decide +kernel

theorem ok_root_3_5_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9301 = some suffix9302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l ([428297774969335806] ++ tail) = some tail from by
      intro tail
      rfl) suffix9302
  | decide +kernel

theorem ok_root_3_5_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9302 = some suffix9303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r ([5574363699899966] ++ tail) = some tail from by
      intro tail
      rfl) suffix9303
  | decide +kernel

theorem ok_root_3_5_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9303 = some suffix9304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l ([1684352860820639334] ++ tail) = some tail from by
      intro tail
      rfl) suffix9304
  | decide +kernel

theorem ok_root_3_5_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9304 = some suffix9305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r ([1058351928899620622] ++ tail) = some tail from by
      intro tail
      rfl) suffix9305
  | decide +kernel

theorem ok_root_3_5_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9305 = some suffix9306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l ([941382487935119358] ++ tail) = some tail from by
      intro tail
      rfl) suffix9306
  | decide +kernel

theorem ok_root_3_5_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9306 = some suffix9307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r ([40925655481851902] ++ tail) = some tail from by
      intro tail
      rfl) suffix9307
  | decide +kernel

theorem ok_root_3_5_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9307 = some suffix9308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l ([2179749352498851166] ++ tail) = some tail from by
      intro tail
      rfl) suffix9308
  | decide +kernel

theorem ok_root_3_5_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9308 = some suffix9309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r ([1567259313857015206] ++ tail) = some tail from by
      intro tail
      rfl) suffix9309
  | decide +kernel

theorem ok_root_3_5_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9309 = some suffix9341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 2558051635444932014, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 17, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9341
  | decide +kernel

theorem ok_root_3_5_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9341 = some suffix9373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r ([0, 119, 171, 119, 539, 119, 119, 119, 119, 171, 171, 171, 171, 119, 171, 119, 119, 1414136523009101646, 539, 21, 119, 905229310051577830, 119, 119, 539, 171, 539, 539, 2116698468395634158, 1585273334602215070, 119, 1224985373019459358] ++ tail) = some tail from by
      intro tail
      rfl) suffix9373
  | decide +kernel

theorem ok_root_3_5_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9373 = some suffix9374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l ([2296842805262748878] ++ tail) = some tail from by
      intro tail
      rfl) suffix9374
  | decide +kernel

theorem ok_root_3_5_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9374 = some suffix9375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r ([1846482413302082830] ++ tail) = some tail from by
      intro tail
      rfl) suffix9375
  | decide +kernel

theorem ok_root_3_5_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9375 = some suffix9405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9405
  | decide +kernel

theorem ok_root_3_5_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9405 = some suffix9438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix9438
  | decide +kernel

theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.r suffix8785 = some suffix9438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.r suffix8786 = some suffix9438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_3_5_4_b19_b0
            · exact ok_root_3_5_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
            · exact ok_root_3_5_4_b19_b2
            · exact ok_root_3_5_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
            · exact ok_root_3_5_4_b19_b4
            · exact ok_root_3_5_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
            · exact ok_root_3_5_4_b19_b6
            · exact ok_root_3_5_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
            · exact ok_root_3_5_4_b19_b8
            · exact ok_root_3_5_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_3_5_4_b19_b10
            · exact ok_root_3_5_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9200)
            · exact ok_root_3_5_4_b19_b12
            · exact ok_root_3_5_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_3_5_4_b19_b14
            · exact ok_root_3_5_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_3_5_4_b19_b16
            · exact ok_root_3_5_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
            · exact ok_root_3_5_4_b19_b18
            · exact ok_root_3_5_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9304)
            · exact ok_root_3_5_4_b19_b20
            · exact ok_root_3_5_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9306)
            · exact ok_root_3_5_4_b19_b22
            · exact ok_root_3_5_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9308)
            · exact ok_root_3_5_4_b19_b24
            · exact ok_root_3_5_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9341)
            · exact ok_root_3_5_4_b19_b26
            · exact ok_root_3_5_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9374)
            · exact ok_root_3_5_4_b19_b28
            · exact ok_root_3_5_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
            · exact ok_root_3_5_4_b19_b30
            · exact ok_root_3_5_4_b19_b31

theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.l suffix9438 = some suffix9438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9438
  | decide +kernel

theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.r suffix9438 = some suffix9440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9440
  | decide +kernel

theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.l suffix9440 = some suffix9446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.l ([0, 2467979496043392414, 2332960346972631038, 3215578369040108694, 2035634386604347070, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9446
  | decide +kernel

theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.r suffix9446 = some suffix9636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.r ([0, 2053647669286743558, 1432149972072062638, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 1927547024533716838, 1148722149964382022, 0, 119, 119, 119, 1059, 119, 119, 119, 119, 0, 119, 1059, 119, 119, 119, 1059, 1059, 1059, 119, 1059, 1059, 1059, 1059, 119, 1059, 119, 119, 119, 119, 1059, 119, 119, 1059, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 17, 4017217602822388678, 0, 1059, 119, 119, 1059, 1059, 119, 1059, 119, 119, 1059, 119, 119, 17, 17, 1441158703610285894, 617034409361711102, 1252006703628623590, 17, 17, 2260814265463901414, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9636
  | decide +kernel

theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.l suffix9636 = some suffix9637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.l ([3116498323864939226] ++ tail) = some tail from by
      intro tail
      rfl) suffix9637
  | decide +kernel

theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.r suffix9637 = some suffix9644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.r ([0, 3017418917687442322, 2630108868941122410, 17, 2666137614320044802, 3053447577427069562, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9644
  | decide +kernel

theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.l suffix9644 = some suffix9651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.l ([0, 3517635972651031330, 3563349645407033738, 3463276031891577674, 3778933338320935490, 3260931102927231906, 3224585517685701594] ++ tail) = some tail from by
      intro tail
      rfl) suffix9651
  | decide +kernel

theorem ok_root_3_5_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9652 = some suffix9653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l ([3242599388526607186] ++ tail) = some tail from by
      intro tail
      rfl) suffix9653
  | decide +kernel

theorem ok_root_3_5_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9653 = some suffix9686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9686
  | decide +kernel

theorem ok_root_3_5_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9686 = some suffix9719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l ([0, 171, 171, 539, 171, 3725171034148575666, 171, 1123, 171, 171, 171, 539, 171, 3788458906154441002, 171, 1123, 171, 539, 171, 539, 171, 3580607091062086426, 171, 1123, 119, 539, 171, 539, 171, 3661979756032694858, 171, 3788485328759691530, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9719
  | decide +kernel

theorem ok_root_3_5_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9719 = some suffix9752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9752
  | decide +kernel

theorem ok_root_3_5_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9752 = some suffix9753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l ([3134512791185947402] ++ tail) = some tail from by
      intro tail
      rfl) suffix9753
  | decide +kernel

theorem ok_root_3_5_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9753 = some suffix9785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 1059, 1059, 1059, 171, 171, 171, 171, 171, 1059, 171, 171, 171, 171, 171, 171, 171, 1059, 1059, 1059, 171, 171, 171, 171, 171, 1059, 1059, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9785
  | decide +kernel

theorem ok_root_3_5_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9785 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 3788326999169177930, 171, 3950909781711001562, 171, 17, 1059, 3959802674739681274, 1059, 119, 119, 119, 119, 119, 119, 119, 119, 17, 171, 3788335829588384058, 3761085524941478330, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_3_5_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9816 = some suffix9849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r ([0, 119, 171, 119, 171, 119, 171, 119, 119, 171, 171, 171, 171, 171, 171, 171, 171, 119, 171, 119, 119, 119, 119, 119, 119, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9849
  | decide +kernel

theorem ok_root_3_5_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9849 = some suffix9850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l ([3733659101259897354] ++ tail) = some tail from by
      intro tail
      rfl) suffix9850
  | decide +kernel

theorem ok_root_3_5_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9850 = some suffix9851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r ([3323663950197528978] ++ tail) = some tail from by
      intro tail
      rfl) suffix9851
  | decide +kernel

theorem ok_root_3_5_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9851 = some suffix9852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l ([3815463100820232186] ++ tail) = some tail from by
      intro tail
      rfl) suffix9852
  | decide +kernel

theorem ok_root_3_5_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9852 = some suffix9877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9877
  | decide +kernel

theorem ok_root_3_5_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9877 = some suffix9878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l ([3580369459271367186] ++ tail) = some tail from by
      intro tail
      rfl) suffix9878
  | decide +kernel

theorem ok_root_3_5_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9878 = some suffix9879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r ([3206570213706410378] ++ tail) = some tail from by
      intro tail
      rfl) suffix9879
  | decide +kernel

theorem ok_root_3_5_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9879 = some suffix9880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l ([4022048356321728634] ++ tail) = some tail from by
      intro tail
      rfl) suffix9880
  | decide +kernel

theorem ok_root_3_5_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9880 = some suffix9907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9907
  | decide +kernel

theorem ok_root_3_5_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9907 = some suffix9908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l ([2765217596089146414] ++ tail) = some tail from by
      intro tail
      rfl) suffix9908
  | decide +kernel

theorem ok_root_3_5_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9908 = some suffix9909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r ([2287835623485533222] ++ tail) = some tail from by
      intro tail
      rfl) suffix9909
  | decide +kernel

theorem ok_root_3_5_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9909 = some suffix9910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l ([2828268656348568590] ++ tail) = some tail from by
      intro tail
      rfl) suffix9910
  | decide +kernel

theorem ok_root_3_5_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9910 = some suffix9936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 2540037142488292670, 171, 2603087751944183070, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9936
  | decide +kernel

theorem ok_root_3_5_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9936 = some suffix9937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9937
  | decide +kernel

theorem ok_root_3_5_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9937 = some suffix9938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r ([2377907530024758210] ++ tail) = some tail from by
      intro tail
      rfl) suffix9938
  | decide +kernel

theorem ok_root_3_5_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9938 = some suffix9939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l ([2810253948476120002] ++ tail) = some tail from by
      intro tail
      rfl) suffix9939
  | decide +kernel

theorem ok_root_3_5_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9939 = some suffix9971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r ([0, 119, 171, 119, 119, 119, 119, 119, 119, 171, 171, 171, 171, 1059, 171, 1059, 171, 17, 171, 119, 171, 119, 1059, 119, 119, 17, 171, 17, 171, 1059, 1059, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix9971
  | decide +kernel

theorem ok_root_3_5_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9971 = some suffix9971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9971
  | decide +kernel

theorem ok_root_3_5_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9971 = some suffix9972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r ([2801246238644693802] ++ tail) = some tail from by
      intro tail
      rfl) suffix9972
  | decide +kernel

theorem ok_root_3_5_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9972 = some suffix9973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l ([3472494586604034698] ++ tail) = some tail from by
      intro tail
      rfl) suffix9973
  | decide +kernel

theorem ok_root_3_5_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9973 = some suffix9974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r ([2945361972113914458] ++ tail) = some tail from by
      intro tail
      rfl) suffix9974
  | decide +kernel

theorem ok_root_3_5_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9974 = some suffix9974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9974
  | decide +kernel

theorem ok_root_3_5_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9974 = some suffix9975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9975
  | decide +kernel

theorem ok_root_3_5_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9975 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l ([3368700534281657010] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
