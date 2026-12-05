import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.l suffix7004 = some suffix7107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.l ([0, 6538702124997782, 6670609382792130, 169001543636377598, 6169284123605738, 5675526252945270, 6793938634841302, 6881848369273826, 7233601526643910, 970853374204145662, 0, 593373921205153190, 422263609543552406, 1517068279579848478, 839, 839, 269048983495380414, 839, 839, 1453947516052541270, 467, 944751337493933390, 467, 809661000988454214, 467, 467, 1670181999666409038, 467, 839, 467, 476258495279836518, 467, 467, 467, 1589073165779119830, 908471448097091358, 0, 839, 839, 839, 839, 0, 839, 1131, 6820585303865794, 839, 839, 839, 6978785890138802, 839, 839, 1131, 839, 839, 839, 839, 6882200766282226, 839, 1131, 839, 839, 839, 839, 839, 839, 1131, 839, 839, 839, 839, 6767409183792066, 2297825904140746338, 0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 839, 839, 839, 467, 839, 467, 839, 839, 839, 839, 839, 839, 839, 839, 839, 529614659686260734] ++ tail) = some tail from by
      intro tail
      rfl) suffix7107
  | decide +kernel

theorem ok_root_10_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.r suffix7107 = some suffix7108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.r ([268599162989912062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7108
  | decide +kernel

theorem ok_root_10_1_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7109 = some suffix7110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l ([6793729099766546] ++ tail) = some tail from by
      intro tail
      rfl) suffix7110
  | decide +kernel

theorem ok_root_10_1_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7110 = some suffix7110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7110
  | decide +kernel

theorem ok_root_10_1_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7110 = some suffix7111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7111
  | decide +kernel

theorem ok_root_10_1_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7111 = some suffix7111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7111
  | decide +kernel

theorem ok_root_10_1_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7111 = some suffix7112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l ([7118376772964038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7112
  | decide +kernel

theorem ok_root_10_1_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7112 = some suffix7112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7112
  | decide +kernel

theorem ok_root_10_1_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7112 = some suffix7113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l ([7268022329503062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7113
  | decide +kernel

theorem ok_root_10_1_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7113 = some suffix7113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7113
  | decide +kernel

theorem ok_root_10_1_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7113 = some suffix7114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l ([6380356088584778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7114
  | decide +kernel

theorem ok_root_10_1_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7114 = some suffix7115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r ([6688107423431418] ++ tail) = some tail from by
      intro tail
      rfl) suffix7115
  | decide +kernel

theorem ok_root_10_1_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7115 = some suffix7116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l ([6556235091540426] ++ tail) = some tail from by
      intro tail
      rfl) suffix7116
  | decide +kernel

theorem ok_root_10_1_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7116 = some suffix7117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7117
  | decide +kernel

theorem ok_root_10_1_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7117 = some suffix7134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7134
  | decide +kernel

theorem ok_root_10_1_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7134 = some suffix7135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r ([6950933475974814] ++ tail) = some tail from by
      intro tail
      rfl) suffix7135
  | decide +kernel

theorem ok_root_10_1_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7135 = some suffix7156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7156
  | decide +kernel

theorem ok_root_10_1_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7156 = some suffix7157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r ([7100656253857062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7157
  | decide +kernel

theorem ok_root_10_1_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7157 = some suffix7158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l ([6978558399437610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7158
  | decide +kernel

theorem ok_root_10_1_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7158 = some suffix7159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r ([7242354980305922] ++ tail) = some tail from by
      intro tail
      rfl) suffix7159
  | decide +kernel

theorem ok_root_10_1_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7159 = some suffix7160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l ([7048884416158338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7160
  | decide +kernel

theorem ok_root_10_1_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7160 = some suffix7161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r ([7251108383640410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7161
  | decide +kernel

theorem ok_root_10_1_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7161 = some suffix7192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 683577863737716038, 455, 455, 647, 1580145225850826318, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7192
  | decide +kernel

theorem ok_root_10_1_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7192 = some suffix7193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r ([485357486575554398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7193
  | decide +kernel

theorem ok_root_10_1_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7193 = some suffix7220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7220
  | decide +kernel

theorem ok_root_10_1_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7220 = some suffix7221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r ([8231133072953230] ++ tail) = some tail from by
      intro tail
      rfl) suffix7221
  | decide +kernel

theorem ok_root_10_1_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7221 = some suffix7254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 455, 1131, 1131, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7254
  | decide +kernel

theorem ok_root_10_1_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7254 = some suffix7255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r ([6855335959722770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7255
  | decide +kernel

theorem ok_root_10_1_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7255 = some suffix7287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7287
  | decide +kernel

theorem ok_root_10_1_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7287 = some suffix7288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r ([6943262706293378] ++ tail) = some tail from by
      intro tail
      rfl) suffix7288
  | decide +kernel

theorem ok_root_10_1_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7288 = some suffix7321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7321
  | decide +kernel

theorem ok_root_10_1_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7321 = some suffix7340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r ([0, 455, 455, 455, 7215923684465774, 455, 1228424264103923710, 455, 151929150933618054, 455, 1444949198790151966, 455, 7400684335926446, 7673311344324006, 455, 455, 839, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7340
  | decide +kernel

theorem ok_root_10_1_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7340 = some suffix7373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7373
  | decide +kernel

theorem ok_root_10_1_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7373 = some suffix7393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7393
  | decide +kernel

theorem ok_root_10_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.l suffix7108 = some suffix7393 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.l suffix7109 = some suffix7393
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7157)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7110)
            · exact ok_root_10_1_11_b2_b0
            · exact ok_root_10_1_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
            · exact ok_root_10_1_11_b2_b2
            · exact ok_root_10_1_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
            · exact ok_root_10_1_11_b2_b4
            · exact ok_root_10_1_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
            · exact ok_root_10_1_11_b2_b6
            · exact ok_root_10_1_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7114)
            · exact ok_root_10_1_11_b2_b8
            · exact ok_root_10_1_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7116)
            · exact ok_root_10_1_11_b2_b10
            · exact ok_root_10_1_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_10_1_11_b2_b12
            · exact ok_root_10_1_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7156)
            · exact ok_root_10_1_11_b2_b14
            · exact ok_root_10_1_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_10_1_11_b2_b16
            · exact ok_root_10_1_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7160)
            · exact ok_root_10_1_11_b2_b18
            · exact ok_root_10_1_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7192)
            · exact ok_root_10_1_11_b2_b20
            · exact ok_root_10_1_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7220)
            · exact ok_root_10_1_11_b2_b22
            · exact ok_root_10_1_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
            · exact ok_root_10_1_11_b2_b24
            · exact ok_root_10_1_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7287)
            · exact ok_root_10_1_11_b2_b26
            · exact ok_root_10_1_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_10_1_11_b2_b28
            · exact ok_root_10_1_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
            · exact ok_root_10_1_11_b2_b30
            · exact ok_root_10_1_11_b2_b31

theorem ok_root_10_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.r suffix7393 = some suffix7394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.r ([373082468613976062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7394
  | decide +kernel

theorem ok_root_10_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.l suffix7394 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.l ([0, 2903441216418246654, 3343491721041178358, 0, 839, 839, 467, 467, 839, 467, 839, 839, 839, 839, 2948353629676605222] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_10_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.r suffix7409 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_10_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.l suffix7409 = some suffix7523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.l ([0, 2308851614017351678, 2102055467224297470, 2605156469638401638, 1186501335761735678, 0, 3219497774996037630, 455, 647, 455, 647, 647, 2931584426998439934, 455, 455, 4079350872667454878, 647, 2525908608467996670, 0, 455, 455, 455, 455, 455, 455, 455, 647, 455, 455, 455, 455, 455, 455, 455, 2436109294938206206, 3961892244982062350, 4070194140485369038, 0, 455, 3255438465156644862, 455, 455, 4105778734815616070, 455, 839, 839, 455, 455, 839, 455, 455, 839, 839, 455, 455, 839, 3998189322410458446, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 2840539917637373694, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 3943279712759782298, 4033589199935896402, 3727669880205147130] ++ tail) = some tail from by
      intro tail
      rfl) suffix7523
  | decide +kernel

theorem ok_root_10_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.r suffix7523 = some suffix7524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7524
  | decide +kernel

theorem ok_root_10_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.l suffix7524 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.l ([0, 5566803828308466, 580970514097093838, 5285590576429562, 0, 839, 839, 839, 839, 839, 839, 839, 839, 0, 1131, 1423143652485078094, 0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 456333615404138494, 1963575617386756042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_10_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.r suffix7559 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.r ([934620073958506070] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_10_1_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7561 = some suffix7562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([5896605785291106] ++ tail) = some tail from by
      intro tail
      rfl) suffix7562
  | decide +kernel

theorem ok_root_10_1_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7562 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([6318637576346186] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_10_1_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7563 = some suffix7564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([6178037837388002] ++ tail) = some tail from by
      intro tail
      rfl) suffix7564
  | decide +kernel

theorem ok_root_10_1_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7564 = some suffix7565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([6494542315567562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7565
  | decide +kernel

theorem ok_root_10_1_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7565 = some suffix7566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([4896936037227582] ++ tail) = some tail from by
      intro tail
      rfl) suffix7566
  | decide +kernel

theorem ok_root_10_1_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7566 = some suffix7567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([6079597354925558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7567
  | decide +kernel

theorem ok_root_10_1_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7567 = some suffix7568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([6131091474890062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7568
  | decide +kernel

theorem ok_root_10_1_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7568 = some suffix7569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([6493348742536270] ++ tail) = some tail from by
      intro tail
      rfl) suffix7569
  | decide +kernel

theorem ok_root_10_1_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7569 = some suffix7569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7569
  | decide +kernel

theorem ok_root_10_1_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7569 = some suffix7569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7569
  | decide +kernel

theorem ok_root_10_1_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7569 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([5667899288655786] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_10_1_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7570 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_10_1_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7570 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_10_1_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7570 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_10_1_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7570 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([590171228509763618] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_10_1_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7571 = some suffix7572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([5467785039518482] ++ tail) = some tail from by
      intro tail
      rfl) suffix7572
  | decide +kernel

theorem ok_root_10_1_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7572 = some suffix7604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([0, 1131, 1131, 455, 455, 839, 1131, 455, 455, 1131, 1131, 1131, 839, 1131, 1131, 1131, 1131, 1131, 455, 1131, 839, 839, 455, 455, 1131, 1131, 1131, 1131, 839, 839, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix7604
  | decide +kernel

theorem ok_root_10_1_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7604 = some suffix7619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([0, 1131, 1131, 455, 1131, 1131, 1131, 1131, 1131, 455, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix7619
  | decide +kernel

theorem ok_root_10_1_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7619 = some suffix7652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7652
  | decide +kernel

theorem ok_root_10_1_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7652 = some suffix7673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 1131, 1131, 1131, 455, 1131, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7673
  | decide +kernel

theorem ok_root_10_1_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7673 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 455, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_10_1_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7706 = some suffix7727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([0, 943178775992991138, 455, 13, 455, 1131, 13, 839, 7207127557897358, 455, 1131, 839, 13, 455, 455, 839, 1131, 1131, 839, 455, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix7727
  | decide +kernel

theorem ok_root_10_1_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7727 = some suffix7760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7760
  | decide +kernel

theorem ok_root_10_1_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7760 = some suffix7785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix7785
  | decide +kernel

theorem ok_root_10_1_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7785 = some suffix7786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([5171242256463498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7786
  | decide +kernel

theorem ok_root_10_1_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7786 = some suffix7787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([1398047591488288634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7787
  | decide +kernel

theorem ok_root_10_1_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7787 = some suffix7788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([5637340672005650] ++ tail) = some tail from by
      intro tail
      rfl) suffix7788
  | decide +kernel

theorem ok_root_10_1_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7788 = some suffix7789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([772544098463643278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7789
  | decide +kernel

theorem ok_root_10_1_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7789 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([1815817562445838258] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_10_1_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7790 = some suffix7791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([968709695621561010] ++ tail) = some tail from by
      intro tail
      rfl) suffix7791
  | decide +kernel

theorem ok_root_10_1_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7791 = some suffix7816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 1131, 1131, 455, 455, 2648501165148955654, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix7816
  | decide +kernel

theorem ok_root_10_1_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7816 = some suffix7835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([0, 1131, 455, 1131, 455, 1131, 1131, 455, 455, 455, 1131, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix7835
  | decide +kernel

theorem ok_root_10_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_11.l suffix7560 = some suffix7835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.r T3_10.l T4_1.r T5_11.l suffix7561 = some suffix7835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
            · exact ok_root_10_1_11_b10_b0
            · exact ok_root_10_1_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
            · exact ok_root_10_1_11_b10_b2
            · exact ok_root_10_1_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
            · exact ok_root_10_1_11_b10_b4
            · exact ok_root_10_1_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7568)
            · exact ok_root_10_1_11_b10_b6
            · exact ok_root_10_1_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
            · exact ok_root_10_1_11_b10_b8
            · exact ok_root_10_1_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_10_1_11_b10_b10
            · exact ok_root_10_1_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_10_1_11_b10_b12
            · exact ok_root_10_1_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_10_1_11_b10_b14
            · exact ok_root_10_1_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_10_1_11_b10_b16
            · exact ok_root_10_1_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7652)
            · exact ok_root_10_1_11_b10_b18
            · exact ok_root_10_1_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_10_1_11_b10_b20
            · exact ok_root_10_1_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
            · exact ok_root_10_1_11_b10_b22
            · exact ok_root_10_1_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
            · exact ok_root_10_1_11_b10_b24
            · exact ok_root_10_1_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_10_1_11_b10_b26
            · exact ok_root_10_1_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_10_1_11_b10_b28
            · exact ok_root_10_1_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
            · exact ok_root_10_1_11_b10_b30
            · exact ok_root_10_1_11_b10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
