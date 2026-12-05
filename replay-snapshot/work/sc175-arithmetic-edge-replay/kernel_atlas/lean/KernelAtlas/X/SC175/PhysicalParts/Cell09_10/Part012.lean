import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_9.r suffix13595 = some suffix13596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_9.r ([4607688837828565650] ++ tail) = some tail from by
      intro tail
      rfl) suffix13596
  | decide +kernel

theorem ok_root_3_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.l suffix13596 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.l ([4607451438194364686] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_3_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.r suffix13597 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_3_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.l suffix13597 = some suffix13633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.l ([0, 4607585179145691350, 4609285993928893350, 0, 483, 483, 483, 21, 483, 483, 483, 483, 4472705433686376758, 483, 21, 21, 483, 483, 483, 483, 1247, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 4608564868995143242, 4373933881466806278, 21, 4608992804945208250, 21, 4185200863261646854] ++ tail) = some tail from by
      intro tail
      rfl) suffix13633
  | decide +kernel

theorem ok_root_3_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.r suffix13633 = some suffix13634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_9.r ([4608129883074820098] ++ tail) = some tail from by
      intro tail
      rfl) suffix13634
  | decide +kernel

theorem ok_root_3_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.l suffix13634 = some suffix13635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.l ([3906188654760378374] ++ tail) = some tail from by
      intro tail
      rfl) suffix13635
  | decide +kernel

theorem ok_root_3_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.r suffix13635 = some suffix13635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13635
  | decide +kernel

theorem ok_root_3_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.l suffix13635 = some suffix13778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.l ([0, 3134512302202611146, 17, 3377706922607109194, 3823562847688263250, 17, 17, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3895619118050642806, 3197562164653614274, 17, 0, 347, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 347, 347, 347, 483, 483, 483, 483, 483, 347, 483, 483, 483, 483, 483, 483, 483, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 3481289224679334574, 3985691833221915962, 0, 483, 347, 347, 347, 483, 483, 483, 17, 17, 0, 483, 483, 483, 483, 483, 1139, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix13778
  | decide +kernel

theorem ok_root_3_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.r suffix13778 = some suffix13781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_9.r ([0, 4607548688758938002, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix13781
  | decide +kernel

theorem ok_root_3_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.l suffix13781 = some suffix13782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.l ([3251605556924466746] ++ tail) = some tail from by
      intro tail
      rfl) suffix13782
  | decide +kernel

theorem ok_root_3_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.r suffix13782 = some suffix13782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13782
  | decide +kernel

theorem ok_root_3_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.l suffix13782 = some suffix13896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.l ([0, 3697462771036603022, 4075764684510512410, 4102787025262600366, 2900325881394513002, 17, 0, 483, 483, 483, 483, 483, 483, 3598629440913047654, 483, 483, 483, 483, 483, 1139, 483, 1139, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 3868616711270285318, 4318958514901640030, 4608232900274230014, 4608372697600542170, 3797218978315943942, 4607321167355339150, 0, 483, 483, 483, 483, 1139, 1139, 1139, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1139, 1139, 483, 0, 483, 483, 1139, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1139, 483, 2855289717751784174, 17, 3797062248156222422, 3868599633351083538, 3179549170078572734, 3616397797103862694] ++ tail) = some tail from by
      intro tail
      rfl) suffix13896
  | decide +kernel

theorem ok_root_3_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.r suffix13896 = some suffix13901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_9.r ([0, 4607786612465195162, 21, 4021721170676164826, 4327966245838051362] ++ tail) = some tail from by
      intro tail
      rfl) suffix13901
  | decide +kernel

theorem ok_root_3_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.l suffix13901 = some suffix13902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.l ([3958671170893267366] ++ tail) = some tail from by
      intro tail
      rfl) suffix13902
  | decide +kernel

theorem ok_root_3_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.r suffix13902 = some suffix13903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_9.r ([3670440476779136690] ++ tail) = some tail from by
      intro tail
      rfl) suffix13903
  | decide +kernel

theorem ok_root_3_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.l suffix13903 = some suffix14068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.l ([0, 3961267723200645146, 3978842317575333394, 4510935576057448178, 4393674860036806890, 4510372626830214150, 0, 347, 347, 347, 483, 347, 483, 483, 483, 347, 347, 347, 347, 347, 347, 347, 347, 483, 483, 483, 483, 483, 483, 483, 347, 483, 483, 483, 483, 483, 483, 483, 4086858339480537594, 4059150647304684898, 4086365758821230554, 0, 95, 483, 483, 483, 95, 483, 483, 483, 95, 483, 483, 483, 95, 95, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 95, 483, 483, 483, 4609399101544413554, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1247, 483, 483, 483, 483, 483, 483, 483, 4608783332859758194, 13, 3880933004789991626, 3880431628167579282, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 13, 3452158655135524770, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 699, 1247, 483, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 483, 3907655535349336730, 0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1247, 483, 483, 483, 1247, 3898111775142078530] ++ tail) = some tail from by
      intro tail
      rfl) suffix14068
  | decide +kernel

theorem ok_root_3_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.r suffix14068 = some suffix14069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_9.r ([3600610316869544498] ++ tail) = some tail from by
      intro tail
      rfl) suffix14069
  | decide +kernel

theorem ok_root_3_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.l suffix14069 = some suffix14070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.l ([3573439185810212290] ++ tail) = some tail from by
      intro tail
      rfl) suffix14070
  | decide +kernel

theorem ok_root_3_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.r suffix14070 = some suffix14070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14070
  | decide +kernel

theorem ok_root_3_2_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.l suffix14070 = some suffix14216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.l ([0, 4610147293051569610, 4609601893153014398, 21, 0, 483, 483, 483, 483, 483, 483, 1247, 95, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1247, 483, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 483, 4609540474318714986, 0, 483, 483, 1247, 483, 483, 483, 483, 483, 483, 1247, 483, 483, 1247, 1247, 483, 483, 483, 483, 483, 483, 1247, 483, 4608968660388095266, 0, 21, 1247, 4609370971761808442, 21, 1247, 21, 21, 1247, 1247, 1247, 21, 1247, 1247, 4610996526637414858, 21, 21, 21, 4609277420936011838, 21, 4421817958428575770, 4376126654198326522, 4611163171767527250, 0, 483, 483, 483, 483, 1247, 1247, 1247, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 483, 483, 483, 483, 1247, 1247, 1247, 483, 4448452527998929570, 0, 1247, 483, 1247, 1247, 1247, 483, 483, 1247, 483, 1247, 483, 1247, 1247, 1247, 1247, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 4375713237784160074, 4610227508088882654, 4610767364639521282, 4610428913437377238, 4610103140519700002] ++ tail) = some tail from by
      intro tail
      rfl) suffix14216
  | decide +kernel

theorem ok_root_3_2_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.r suffix14216 = some suffix14217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.l T5_9.r ([4609540070256634266] ++ tail) = some tail from by
      intro tail
      rfl) suffix14217
  | decide +kernel

theorem ok_root_3_2_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.l suffix14217 = some suffix14218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.l ([4429431553590763526] ++ tail) = some tail from by
      intro tail
      rfl) suffix14218
  | decide +kernel

theorem ok_root_3_2_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.r suffix14218 = some suffix14218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.l T3_3.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14218
  | decide +kernel

theorem ok_root_3_2_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l suffix14219 = some suffix14252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 483, 347, 483, 483, 483, 347, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14252
  | decide +kernel

theorem ok_root_3_2_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r suffix14252 = some suffix14253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r ([3864260010714849122] ++ tail) = some tail from by
      intro tail
      rfl) suffix14253
  | decide +kernel

theorem ok_root_3_2_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l suffix14253 = some suffix14254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l ([3094039329912125642] ++ tail) = some tail from by
      intro tail
      rfl) suffix14254
  | decide +kernel

theorem ok_root_3_2_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r suffix14254 = some suffix14255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r ([4337146769635870746] ++ tail) = some tail from by
      intro tail
      rfl) suffix14255
  | decide +kernel

theorem ok_root_3_2_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l suffix14255 = some suffix14288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l ([0, 347, 483, 483, 483, 95, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14288
  | decide +kernel

theorem ok_root_3_2_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r suffix14288 = some suffix14321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14321
  | decide +kernel

theorem ok_root_3_2_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l suffix14321 = some suffix14351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14351
  | decide +kernel

theorem ok_root_3_2_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r suffix14351 = some suffix14352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r ([4607345604311288006] ++ tail) = some tail from by
      intro tail
      rfl) suffix14352
  | decide +kernel

theorem ok_root_3_2_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l suffix14352 = some suffix14376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l ([0, 347, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14376
  | decide +kernel

theorem ok_root_3_2_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r suffix14376 = some suffix14384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14384
  | decide +kernel

theorem ok_root_3_2_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l suffix14384 = some suffix14385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l ([2324003941513165178] ++ tail) = some tail from by
      intro tail
      rfl) suffix14385
  | decide +kernel

theorem ok_root_3_2_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r suffix14385 = some suffix14386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r ([3080468178818992258] ++ tail) = some tail from by
      intro tail
      rfl) suffix14386
  | decide +kernel

theorem ok_root_3_2_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l suffix14386 = some suffix14419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14419
  | decide +kernel

theorem ok_root_3_2_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r suffix14419 = some suffix14450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14450
  | decide +kernel

theorem ok_root_3_2_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l suffix14450 = some suffix14464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14464
  | decide +kernel

theorem ok_root_3_2_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r suffix14464 = some suffix14465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r ([3535331430558394782] ++ tail) = some tail from by
      intro tail
      rfl) suffix14465
  | decide +kernel

theorem ok_root_3_2_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l suffix14465 = some suffix14490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14490
  | decide +kernel

theorem ok_root_3_2_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r suffix14490 = some suffix14491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.l T5_9.l.r ([3095243985462640582] ++ tail) = some tail from by
      intro tail
      rfl) suffix14491
  | decide +kernel

theorem ok_root_3_2_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l suffix14491 = some suffix14498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14498
  | decide +kernel

theorem ok_root_3_2_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r suffix14498 = some suffix14499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_2.l.r T5_9.l.r ([3528183287210215802] ++ tail) = some tail from by
      intro tail
      rfl) suffix14499
  | decide +kernel

theorem ok_root_3_2_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l suffix14499 = some suffix14532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14532
  | decide +kernel

theorem ok_root_3_2_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r suffix14532 = some suffix14554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14554
  | decide +kernel

theorem ok_root_3_2_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l suffix14554 = some suffix14583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14583
  | decide +kernel

theorem ok_root_3_2_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r suffix14583 = some suffix14584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_2.l.r T5_9.l.r ([4027203235444087522] ++ tail) = some tail from by
      intro tail
      rfl) suffix14584
  | decide +kernel

theorem ok_root_3_2_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l suffix14584 = some suffix14591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14591
  | decide +kernel

theorem ok_root_3_2_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r suffix14591 = some suffix14592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.l T5_9.l.r ([2938123928253853694] ++ tail) = some tail from by
      intro tail
      rfl) suffix14592
  | decide +kernel

theorem ok_root_3_2_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l suffix14592 = some suffix14593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.l ([1567803820530989330] ++ tail) = some tail from by
      intro tail
      rfl) suffix14593
  | decide +kernel

theorem ok_root_3_2_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r suffix14593 = some suffix14594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_2.l.r T5_9.l.r ([3279047146836200282] ++ tail) = some tail from by
      intro tail
      rfl) suffix14594
  | decide +kernel

theorem ok_root_3_2_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l suffix14594 = some suffix14623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14623
  | decide +kernel

theorem ok_root_3_2_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r suffix14623 = some suffix14643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14643
  | decide +kernel

theorem ok_root_3_2_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l suffix14643 = some suffix14656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14656
  | decide +kernel

theorem ok_root_3_2_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r suffix14656 = some suffix14662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_2.l.r T5_9.l.r ([0, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14662
  | decide +kernel

theorem ok_root_3_2_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.l suffix14218 = some suffix14662 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.l suffix14219 = some suffix14662
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14465)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14252)
            · exact ok_root_3_2_9_b24_b0
            · exact ok_root_3_2_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14254)
            · exact ok_root_3_2_9_b24_b2
            · exact ok_root_3_2_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14288)
            · exact ok_root_3_2_9_b24_b4
            · exact ok_root_3_2_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14351)
            · exact ok_root_3_2_9_b24_b6
            · exact ok_root_3_2_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14386)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14376)
            · exact ok_root_3_2_9_b24_b8
            · exact ok_root_3_2_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14385)
            · exact ok_root_3_2_9_b24_b10
            · exact ok_root_3_2_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14419)
            · exact ok_root_3_2_9_b24_b12
            · exact ok_root_3_2_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14464)
            · exact ok_root_3_2_9_b24_b14
            · exact ok_root_3_2_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14584)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14490)
            · exact ok_root_3_2_9_b24_b16
            · exact ok_root_3_2_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14498)
            · exact ok_root_3_2_9_b24_b18
            · exact ok_root_3_2_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14532)
            · exact ok_root_3_2_9_b24_b20
            · exact ok_root_3_2_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14583)
            · exact ok_root_3_2_9_b24_b22
            · exact ok_root_3_2_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14591)
            · exact ok_root_3_2_9_b24_b24
            · exact ok_root_3_2_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14593)
            · exact ok_root_3_2_9_b24_b26
            · exact ok_root_3_2_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14623)
            · exact ok_root_3_2_9_b24_b28
            · exact ok_root_3_2_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14656)
            · exact ok_root_3_2_9_b24_b30
            · exact ok_root_3_2_9_b24_b31

theorem ok_root_3_2_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.r suffix14662 = some suffix14669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.l T5_9.r ([0, 4608625311772040082, 4607266908164504910, 4003705698777811234, 4042323719561063518, 4212879962758434670, 4193919985617021810] ++ tail) = some tail from by
      intro tail
      rfl) suffix14669
  | decide +kernel

theorem ok_root_3_2_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.l suffix14669 = some suffix14670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.l.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.l ([3868596683075876410] ++ tail) = some tail from by
      intro tail
      rfl) suffix14670
  | decide +kernel

theorem ok_root_3_2_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.r suffix14670 = some suffix14671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_9.r.v) T1_9.r T2_10.r T3_3.l T4_2.r T5_9.r ([3949951549851961786] ++ tail) = some tail from by
      intro tail
      rfl) suffix14671
  | decide +kernel

theorem ok_root_3_2_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.l suffix14672 = some suffix14705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14705
  | decide +kernel

theorem ok_root_3_2_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.r suffix14705 = some suffix14737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14737
  | decide +kernel

theorem ok_root_3_2_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.l suffix14737 = some suffix14770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14770
  | decide +kernel

theorem ok_root_3_2_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.r suffix14770 = some suffix14791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.l T4_2.l.r T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14791
  | decide +kernel

theorem ok_root_3_2_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.l suffix14791 = some suffix14824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.l ([0, 1139, 483, 4608693895988421370, 483, 4609418878828840034, 21, 4374119097183305734, 21, 1139, 483, 1139, 483, 1139, 1139, 4608369414917165578, 4608443537906922530, 4505810294288987390, 483, 1247, 483, 9, 4610794250782022442, 4609823043766215542, 21, 1139, 483, 483, 483, 9, 9, 3073614082095853574, 4608742278245549278] ++ tail) = some tail from by
      intro tail
      rfl) suffix14824
  | decide +kernel

theorem ok_root_3_2_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.r suffix14824 = some suffix14846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.l T5_9.l.r ([0, 483, 483, 21, 483, 483, 483, 483, 21, 21, 483, 483, 21, 21, 483, 483, 483, 483, 4608935586158090106, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix14846
  | decide +kernel

theorem ok_root_3_2_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.l suffix14846 = some suffix14847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.l ([4608381235569214106] ++ tail) = some tail from by
      intro tail
      rfl) suffix14847
  | decide +kernel

theorem ok_root_3_2_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.r suffix14847 = some suffix14855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.l T3_3.r.r T4_2.l.r T5_9.l.r ([0, 483, 21, 483, 483, 483, 483, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix14855
  | decide +kernel

theorem ok_root_3_2_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.l suffix14855 = some suffix14888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1139, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14888
  | decide +kernel

theorem ok_root_3_2_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.r suffix14888 = some suffix14921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.l T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14921
  | decide +kernel

theorem ok_root_3_2_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.l suffix14921 = some suffix14941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.l ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14941
  | decide +kernel

theorem ok_root_3_2_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.r suffix14941 = some suffix14960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_9.r.l T2_10.r.r T3_3.r.l T4_2.l.r T5_9.l.r ([0, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14960
  | decide +kernel

theorem ok_root_3_2_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.l suffix14960 = some suffix14980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_9.r.l T2_10.r.r T3_3.r.r T4_2.l.l T5_9.l.l ([0, 1139, 483, 1139, 483, 1139, 1139, 1139, 1139, 1139, 483, 1139, 483, 1139, 9, 1139, 1139, 1139, 1139, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix14980
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
