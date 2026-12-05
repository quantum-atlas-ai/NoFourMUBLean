import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_07.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.l suffix807 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.l ([0, 1, 1, 1, 3028011203149586430, 1, 1, 2456331647316619262, 1, 13, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.r suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_11.r ([2972699346976862206] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.l suffix819 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.l ([3145359726805409662] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.r suffix820 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_11.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.l suffix821 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.l ([0, 260790970187395038, 1, 468369968697982174, 8563724455546670, 1, 13, 3052556544351801314, 332002011604643838, 13, 1677970340507480062, 3469772829680504438, 2603843955831287806, 13, 3733771487082717182, 3798988600653134870, 3924395082462010878, 13, 4607566227456150694, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 1, 451, 451, 451, 451, 451, 2254605775098846598, 3275837339877294078, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 3655181276666453306, 4028276679684976638] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.r suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_11.r ([3225323085840281598] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.l suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.l ([3924825508894903946] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.r suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_11.r ([4265398458007855102] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.l suffix930 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.l ([0, 988990293746049022, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.r suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_11.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.l suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.r suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.l suffix936 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.l ([0, 8388391072468590, 1, 8625885131705558, 7949650227351366, 360230802641456758, 944306183245877246, 8441545244159158, 0, 451, 451, 451, 451, 451, 451, 1, 747, 1, 747, 1, 131, 451, 451, 451, 131, 451, 451, 451, 131, 1, 1, 1, 131, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 1, 451, 1462341951625166846, 1, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 747, 747, 747, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 747, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 8063322428641262, 1, 1025520004734533630, 1, 0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 451, 747, 451, 451, 451, 747, 747, 747, 747, 747, 747, 747, 747, 0, 747, 747, 747, 1, 747, 1, 747, 747, 451, 747, 747, 747, 747, 747, 747, 747, 0, 747, 747, 747, 451, 747, 747, 747, 747, 747, 747, 747, 0, 747, 451, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.r suffix1145 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_11.r ([0, 1, 1, 1928542995693277134, 2972673950633181182, 1253596642273751038, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.l suffix1152 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.l ([0, 13, 3073206363925520070, 1723959473678294574, 2272006005913034438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.r suffix1157 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_11.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.l suffix1159 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.l ([0, 3607389223533289270, 4210870504230260254, 3508704990684790782, 3062929164383297366, 1, 0, 131, 1, 131, 451, 451, 451, 131, 1, 131, 131, 131, 451, 131, 3499304223655419182, 131, 451, 451, 451, 131, 131, 131, 131, 131, 451, 2865055793191899134, 3500313872483491286, 3607390331110383062, 4309951185879042154, 17, 3688455081675971530, 3702029269889994266, 3589376387323120298, 4336972604062718810, 3742498534546160426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.r suffix1200 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_11.r ([3359692565381688374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.l suffix1201 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.l ([4247110321556635646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.r suffix1202 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_11.r ([3634411842506284238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_2_0_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1204 = some suffix1205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l ([3955475494587964526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1205
  | decide +kernel

theorem ok_root_2_0_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1205 = some suffix1206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r ([4436336127996194814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1206
  | decide +kernel

theorem ok_root_2_0_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1206 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_2_0_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1207 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r ([4562762154853515114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_2_0_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1208 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l ([4316203268745587222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_2_0_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r ([4608137263140322438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_2_0_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_2_0_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1211 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r ([4608400996549868646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_2_0_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1212 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l ([0, 131, 451, 451, 451, 451, 451, 451, 451, 131, 131, 131, 451, 131, 451, 451, 451, 131, 451, 451, 451, 131, 451, 451, 451, 131, 131, 131, 131, 131, 131, 131, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_2_0_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1245 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_2_0_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1275 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l ([3834067423175769002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_0_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1276 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r ([3910057323751247870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_0_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1277 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_2_0_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1310 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_2_0_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1337 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_2_0_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix1357 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_2_0_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.l ([4607663372075615426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_2_0_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.l T5_11.l.r ([3985692999527843874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_2_0_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_2_0_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.l T4_0.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_2_0_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.l ([4608424070477869366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_2_0_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.l T5_11.l.r ([4481089009634256250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_2_0_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_2_0_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1381 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.l T3_2.r.r T4_0.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_2_0_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1381 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.l ([0, 131, 451, 451, 451, 131, 451, 451, 451, 131, 131, 131, 131, 131, 131, 131, 131, 131, 451, 131, 451, 451, 451, 131, 131, 131, 131, 131, 131, 131, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_2_0_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1412 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 17, 451, 451, 451, 451, 451, 451, 17, 451, 17, 17, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

theorem ok_root_2_0_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1434 = some suffix1435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.l ([4607680535774279714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1435
  | decide +kernel

theorem ok_root_2_0_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1435 = some suffix1436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.l T4_0.l.r T5_11.l.r ([4607301520459820570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1436
  | decide +kernel

theorem ok_root_2_0_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1436 = some suffix1469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 131, 131, 131, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 131, 131, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1469
  | decide +kernel

theorem ok_root_2_0_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1469 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_2_0_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1492 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_2_0_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix1511 = some suffix1525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_7.l.r T3_2.r.r T4_0.l.r T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1525
  | decide +kernel

theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.l suffix1203 = some suffix1525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.l suffix1204 = some suffix1525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
            · exact ok_root_2_0_11_b20_b0
            · exact ok_root_2_0_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_2_0_11_b20_b2
            · exact ok_root_2_0_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_2_0_11_b20_b4
            · exact ok_root_2_0_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_2_0_11_b20_b6
            · exact ok_root_2_0_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_2_0_11_b20_b8
            · exact ok_root_2_0_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_0_11_b20_b10
            · exact ok_root_2_0_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
            · exact ok_root_2_0_11_b20_b12
            · exact ok_root_2_0_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_2_0_11_b20_b14
            · exact ok_root_2_0_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_2_0_11_b20_b16
            · exact ok_root_2_0_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_2_0_11_b20_b18
            · exact ok_root_2_0_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
            · exact ok_root_2_0_11_b20_b20
            · exact ok_root_2_0_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_2_0_11_b20_b22
            · exact ok_root_2_0_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1412)
            · exact ok_root_2_0_11_b20_b24
            · exact ok_root_2_0_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
            · exact ok_root_2_0_11_b20_b26
            · exact ok_root_2_0_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_2_0_11_b20_b28
            · exact ok_root_2_0_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
            · exact ok_root_2_0_11_b20_b30
            · exact ok_root_2_0_11_b20_b31

theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.r suffix1525 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_11.r ([0, 3395722027575274466, 3616398053479599058, 3571362652827429650, 3886614082250820242, 3598383856599222778, 3706470029015099946, 3796542368625125610, 3949664434411596002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.l suffix1534 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.l ([0, 4238069299425582334, 13, 4607645548509100562, 13, 4607391097295022050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.r suffix1540 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_11.r ([4607609902915436222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.l suffix1541 = some suffix1610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.l ([0, 2640074953684164230, 1, 0, 131, 131, 131, 131, 131, 1, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 2990397890352070454, 2874696811069578670, 1, 1974135970752110366, 1, 2505630760715689342, 1, 3490349749599476950, 17, 0, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 3463275752509365154, 3643920067936132126, 3625405124740160534, 3135005278047575222, 3090004363096104182, 3332671530969889950, 3171429418371390542, 3431917586856549534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1610
  | decide +kernel

theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.r suffix1610 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_11.r ([3431750486138420310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.l suffix1611 = some suffix1612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.l ([3545210079751970134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1612
  | decide +kernel

theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.r suffix1612 = some suffix1613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_11.r ([3733491498415750374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1613
  | decide +kernel

theorem ok_root_2_0_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix1614 = some suffix1647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l ([0, 131, 131, 131, 131, 131, 131, 131, 451, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 71, 131, 131, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix1647
  | decide +kernel

theorem ok_root_2_0_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix1647 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r ([0, 451, 1, 451, 1, 451, 451, 451, 451, 1, 1, 451, 451, 451, 451, 131, 1, 451, 451, 131, 451, 451, 451, 131, 1, 131, 1, 131, 451, 131, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_2_0_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix1678 = some suffix1701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l ([0, 451, 451, 451, 451, 451, 1849186048479862246, 1, 451, 451, 451, 131, 451, 131, 451, 451, 451, 131, 131, 131, 131, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1701
  | decide +kernel

theorem ok_root_2_0_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix1701 = some suffix1722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r ([0, 451, 451, 451, 451, 1, 451, 451, 451, 451, 1, 451, 451, 451, 451, 1, 1, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1722
  | decide +kernel

theorem ok_root_2_0_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix1722 = some suffix1755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l ([0, 131, 451, 451, 451, 451, 451, 451, 451, 131, 131, 131, 451, 451, 451, 451, 451, 131, 131, 131, 131, 131, 451, 451, 451, 71, 131, 131, 131, 131, 131, 131, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1755
  | decide +kernel

theorem ok_root_2_0_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix1755 = some suffix1788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1788
  | decide +kernel

theorem ok_root_2_0_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix1788 = some suffix1821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1821
  | decide +kernel

theorem ok_root_2_0_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix1821 = some suffix1854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1854
  | decide +kernel

theorem ok_root_2_0_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix1854 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l ([0, 131, 131, 131, 131, 71, 131, 131, 131, 71, 131, 71, 131, 71, 1, 71, 131, 71, 131, 71, 71, 71, 131, 71, 71, 71, 131, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_2_0_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix1885 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r ([0, 1, 1, 1, 1, 1, 1, 131, 1, 131, 1, 131, 1, 131, 1, 131, 1, 131, 1, 131, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_2_0_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix1906 = some suffix1907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l ([2235854072479489574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1907
  | decide +kernel

theorem ok_root_2_0_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix1907 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r ([2775086588844056142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_2_0_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix1908 = some suffix1941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l ([0, 71, 131, 131, 451, 451, 451, 451, 451, 71, 747, 71, 747, 71, 747, 71, 747, 71, 71, 71, 71, 71, 71, 71, 131, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1941
  | decide +kernel

theorem ok_root_2_0_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix1941 = some suffix1974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r ([0, 451, 1, 451, 451, 451, 451, 451, 451, 1, 1, 747, 1, 747, 747, 747, 747, 131, 451, 131, 451, 451, 451, 451, 451, 131, 1901046805186936718, 1766474502931505150, 1, 747, 1550232226608254654, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1974
  | decide +kernel

theorem ok_root_2_0_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix1974 = some suffix2007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l ([0, 451, 451, 747, 451, 451, 451, 451, 451, 747, 747, 747, 747, 747, 747, 747, 747, 71, 131, 451, 451, 451, 451, 451, 451, 71, 71, 1930417787277155630, 2199781501204176254, 71, 71, 747, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix2007
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
