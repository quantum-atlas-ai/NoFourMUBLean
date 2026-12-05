import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_04.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.r suffix6512 = some suffix6641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.r ([0, 9, 2360835688873618982, 0, 9, 9, 9, 867, 867, 867, 867, 867, 867, 0, 9, 1379513255262023246, 13, 1352562026199936694, 1132149527748287942, 867, 867, 867, 867, 867, 867, 867, 867, 13, 867, 1487696403627240718, 867, 867, 9, 2962571958640158886, 9, 2756817878130216398, 2784173478320959038, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 195, 195, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 2325603428335159770, 9, 3045695583246387338, 3145152646186928674] ++ tail) = some tail from by
      intro tail
      rfl) suffix6641
  | decide +kernel

theorem ok_root_7_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.l suffix6641 = some suffix6641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6641
  | decide +kernel

theorem ok_root_7_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.r suffix6641 = some suffix6650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.l T4_2.r T5_2.r ([0, 9, 0, 195, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6650
  | decide +kernel

theorem ok_root_7_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.l suffix6650 = some suffix6657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.l ([0, 3281676582647529678, 2543414678359433222, 3826407952008347654, 4610446865567199246, 2885542564900110342, 3038805380565237766] ++ tail) = some tail from by
      intro tail
      rfl) suffix6657
  | decide +kernel

theorem ok_root_7_2_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix6658 = some suffix6677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l ([0, 9, 1218140133200792226, 9, 1134387808766648326, 539842615794389566, 485878585111311094, 9, 867, 867, 867, 2499281146457260458, 1271, 2639107899936453410, 195, 1884875188174620330, 867, 1877172771966361606, 2733684123512824434] ++ tail) = some tail from by
      intro tail
      rfl) suffix6677
  | decide +kernel

theorem ok_root_7_2_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix6677 = some suffix6702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r ([0, 934606871184013922, 736589225394985530, 916645249207368410, 718627603451894426, 323476319684252738, 188262777788659074, 195, 170301155862312442, 867, 1271, 195, 867, 1271, 1271, 195, 195, 1344575174821906370, 1042921961045178474, 867, 867, 1271, 1271, 1035537032648658950, 369092850165485958] ++ tail) = some tail from by
      intro tail
      rfl) suffix6702
  | decide +kernel

theorem ok_root_7_2_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix6702 = some suffix6703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l ([2381814860734432206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6703
  | decide +kernel

theorem ok_root_7_2_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix6703 = some suffix6716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 867, 867, 891659459502510086, 540088675053081278] ++ tail) = some tail from by
      intro tail
      rfl) suffix6716
  | decide +kernel

theorem ok_root_7_2_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix6716 = some suffix6723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l ([0, 2273365432039473158, 1271, 2282425356388171782, 1886320021971927046, 2003299074087510022, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6723
  | decide +kernel

theorem ok_root_7_2_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6723 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r ([1598116841200615430] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_7_2_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6724 = some suffix6726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l ([0, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6726
  | decide +kernel

theorem ok_root_7_2_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6726 = some suffix6727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r ([1553467804551581702] ++ tail) = some tail from by
      intro tail
      rfl) suffix6727
  | decide +kernel

theorem ok_root_7_2_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6727 = some suffix6752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l ([0, 867, 867, 867, 867, 3025885235489435758, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 1271, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6752
  | decide +kernel

theorem ok_root_7_2_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6752 = some suffix6785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r ([0, 867, 867, 867, 867, 867, 867, 195, 195, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 1271, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6785
  | decide +kernel

theorem ok_root_7_2_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6785 = some suffix6806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l ([0, 867, 195, 195, 867, 195, 195, 867, 867, 867, 195, 867, 195, 867, 195, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6806
  | decide +kernel

theorem ok_root_7_2_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6806 = some suffix6839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 867, 867, 867, 867, 867, 867, 195, 195, 867, 867, 867, 867, 867, 867, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6839
  | decide +kernel

theorem ok_root_7_2_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6839 = some suffix6860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l ([0, 2606499467882479622, 1271, 2624557778196275206, 1271, 1271, 2534503395123773446, 2309455535606161414, 1, 1271, 2876657892963115014, 867, 1271, 1, 2534538519349575686, 1271, 2372453299734249478, 1271, 867, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6860
  | decide +kernel

theorem ok_root_7_2_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6860 = some suffix6893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r ([0, 1271, 1271, 195, 195, 1271, 1271, 1271, 1271, 1271, 1271, 867, 867, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 2111385370671874054, 1271, 1271, 1271, 867, 867, 1271, 1271, 1271, 1271] ++ tail) = some tail from by
      intro tail
      rfl) suffix6893
  | decide +kernel

theorem ok_root_7_2_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6893 = some suffix6908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l ([0, 2642607292425437190, 195, 195, 195, 2912708594373984262, 195, 2948772485621039110, 195, 2552579254657204230, 195, 2381504427981537286, 867, 867, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6908
  | decide +kernel

theorem ok_root_7_2_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6908 = some suffix6940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 867, 195, 195, 195, 17, 1823357511010729990, 195, 867, 867, 195, 195, 2354500302211440646, 867, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6940
  | decide +kernel

theorem ok_root_7_2_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix6940 = some suffix6941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l ([2687360149409734662] ++ tail) = some tail from by
      intro tail
      rfl) suffix6941
  | decide +kernel

theorem ok_root_7_2_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix6941 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r ([2020845194899956230] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_7_2_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix6942 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_7_2_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix6942 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_7_2_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix6942 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_7_2_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6942 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r ([2048239231919611910] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_7_2_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6943 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_7_2_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6943 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_7_2_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6943 = some suffix6944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l ([3182464502203662342] ++ tail) = some tail from by
      intro tail
      rfl) suffix6944
  | decide +kernel

theorem ok_root_7_2_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6944 = some suffix6945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r ([3836099196530139142] ++ tail) = some tail from by
      intro tail
      rfl) suffix6945
  | decide +kernel

theorem ok_root_7_2_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6945 = some suffix6946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l ([3547590065681080326] ++ tail) = some tail from by
      intro tail
      rfl) suffix6946
  | decide +kernel

theorem ok_root_7_2_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6946 = some suffix6955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6955
  | decide +kernel

theorem ok_root_7_2_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6955 = some suffix6956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l ([2687393406910455814] ++ tail) = some tail from by
      intro tail
      rfl) suffix6956
  | decide +kernel

theorem ok_root_7_2_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6956 = some suffix6957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r ([2435315230912020486] ++ tail) = some tail from by
      intro tail
      rfl) suffix6957
  | decide +kernel

theorem ok_root_7_2_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6957 = some suffix6958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l ([2795615957112700934] ++ tail) = some tail from by
      intro tail
      rfl) suffix6958
  | decide +kernel

theorem ok_root_7_2_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6958 = some suffix6959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r ([2507561803644944390] ++ tail) = some tail from by
      intro tail
      rfl) suffix6959
  | decide +kernel

theorem ok_root_7_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.r suffix6657 = some suffix6959 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.l T3_7.r T4_2.l T5_2.r suffix6658 = some suffix6959
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
            · exact ok_root_7_2_2_b21_b0
            · exact ok_root_7_2_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
            · exact ok_root_7_2_2_b21_b2
            · exact ok_root_7_2_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
            · exact ok_root_7_2_2_b21_b4
            · exact ok_root_7_2_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
            · exact ok_root_7_2_2_b21_b6
            · exact ok_root_7_2_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_7_2_2_b21_b8
            · exact ok_root_7_2_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
            · exact ok_root_7_2_2_b21_b10
            · exact ok_root_7_2_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_7_2_2_b21_b12
            · exact ok_root_7_2_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
            · exact ok_root_7_2_2_b21_b14
            · exact ok_root_7_2_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_7_2_2_b21_b16
            · exact ok_root_7_2_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_2_2_b21_b18
            · exact ok_root_7_2_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_2_2_b21_b20
            · exact ok_root_7_2_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_7_2_2_b21_b22
            · exact ok_root_7_2_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6944)
            · exact ok_root_7_2_2_b21_b24
            · exact ok_root_7_2_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6946)
            · exact ok_root_7_2_2_b21_b26
            · exact ok_root_7_2_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
            · exact ok_root_7_2_2_b21_b28
            · exact ok_root_7_2_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
            · exact ok_root_7_2_2_b21_b30
            · exact ok_root_7_2_2_b21_b31

theorem ok_root_7_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.l suffix6959 = some suffix6960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.l ([3890922439523648510] ++ tail) = some tail from by
      intro tail
      rfl) suffix6960
  | decide +kernel

theorem ok_root_7_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.r suffix6960 = some suffix6997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.l T3_7.r T4_2.r T5_2.r ([0, 1544004035663632498, 0, 195, 195, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 867, 867, 195, 195, 3030858307096025098, 0, 195, 0, 195, 195, 195, 195, 195, 195, 195, 195, 2508502032764924078, 3467709098852659206, 2606895893337825286] ++ tail) = some tail from by
      intro tail
      rfl) suffix6997
  | decide +kernel

theorem ok_root_7_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.l suffix6997 = some suffix6998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6998
  | decide +kernel

theorem ok_root_7_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.r suffix6998 = some suffix7128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.l T5_2.r ([0, 3387312029142375582, 3197791993001160078, 3243214682360196606, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 0, 867, 395, 867, 867, 867, 395, 867, 395, 867, 395, 867, 395, 867, 395, 867, 395, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 395, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 3544339907704134926, 3697716977846009326, 4608041056263428010, 0, 395, 867, 395, 867, 395, 867, 395, 867, 395, 395, 867, 867, 867, 867, 867, 4608458286624921850, 0, 867, 867, 867, 395, 867, 867, 867, 395, 867, 867, 867, 0, 867, 867, 867, 867, 867, 867, 0, 867, 867, 867, 867, 4607673247997637986, 4608209088150689626] ++ tail) = some tail from by
      intro tail
      rfl) suffix7128
  | decide +kernel

theorem ok_root_7_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.l suffix7128 = some suffix7128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7128
  | decide +kernel

theorem ok_root_7_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.r suffix7128 = some suffix7149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.l T4_2.r T5_2.r ([0, 4293611439256558466, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 4122765087693876910, 0, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7149
  | decide +kernel

theorem ok_root_7_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.l suffix7149 = some suffix7150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.l ([4610095257599988042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7150
  | decide +kernel

theorem ok_root_7_2_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix7151 = some suffix7171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l ([0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7171
  | decide +kernel

theorem ok_root_7_2_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix7171 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r ([0, 867, 395, 867, 395, 867, 867, 867, 519, 867, 395, 867, 395, 867, 395, 519, 395, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_7_2_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix7204 = some suffix7223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l ([0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7223
  | decide +kernel

theorem ok_root_7_2_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix7223 = some suffix7256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r ([0, 867, 867, 867, 195, 867, 195, 195, 195, 867, 395, 867, 867, 867, 395, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7256
  | decide +kernel

theorem ok_root_7_2_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix7256 = some suffix7257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l ([2930569559048241158] ++ tail) = some tail from by
      intro tail
      rfl) suffix7257
  | decide +kernel

theorem ok_root_7_2_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix7257 = some suffix7289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r ([0, 867, 867, 867, 867, 1271, 1271, 1271, 1271, 867, 867, 867, 519, 1, 1271, 1, 867, 867, 867, 867, 867, 1271, 1271, 1271, 867, 867, 867, 867, 867, 1271, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7289
  | decide +kernel

theorem ok_root_7_2_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix7289 = some suffix7290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l ([3092848309965152262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7290
  | decide +kernel

theorem ok_root_7_2_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix7290 = some suffix7323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 867, 195, 195, 195, 867, 519, 867, 195, 867, 867, 867, 195, 867, 867, 867, 195, 867, 867, 867, 195, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7323
  | decide +kernel

theorem ok_root_7_2_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix7323 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l ([4204445094414503942] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_7_2_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix7324 = some suffix7351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r ([0, 867, 395, 867, 395, 867, 395, 867, 395, 395, 867, 395, 395, 867, 395, 867, 867, 867, 395, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7351
  | decide +kernel

theorem ok_root_7_2_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix7351 = some suffix7352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l ([4330694833413034438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7352
  | decide +kernel

theorem ok_root_7_2_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix7352 = some suffix7383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 867, 395, 867, 867, 867, 395, 867, 867, 867, 395, 867, 867, 867, 395, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7383
  | decide +kernel

theorem ok_root_7_2_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix7383 = some suffix7384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l ([3182691569608704006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7384
  | decide +kernel

theorem ok_root_7_2_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix7384 = some suffix7385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r ([2939515125555896326] ++ tail) = some tail from by
      intro tail
      rfl) suffix7385
  | decide +kernel

theorem ok_root_7_2_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix7385 = some suffix7386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l ([3399004603996995590] ++ tail) = some tail from by
      intro tail
      rfl) suffix7386
  | decide +kernel

theorem ok_root_7_2_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix7386 = some suffix7387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r ([3128850589906427910] ++ tail) = some tail from by
      intro tail
      rfl) suffix7387
  | decide +kernel

theorem ok_root_7_2_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix7387 = some suffix7388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l ([3493062535734173702] ++ tail) = some tail from by
      intro tail
      rfl) suffix7388
  | decide +kernel

theorem ok_root_7_2_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix7388 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r ([0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 1, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_7_2_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix7409 = some suffix7410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l ([3880600321003126790] ++ tail) = some tail from by
      intro tail
      rfl) suffix7410
  | decide +kernel

theorem ok_root_7_2_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix7410 = some suffix7427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r ([0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7427
  | decide +kernel

theorem ok_root_7_2_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix7427 = some suffix7428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7428
  | decide +kernel

theorem ok_root_7_2_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix7428 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r ([2705372526650867718] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_7_2_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix7429 = some suffix7430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l ([3038699973528117254] ++ tail) = some tail from by
      intro tail
      rfl) suffix7430
  | decide +kernel

theorem ok_root_7_2_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix7430 = some suffix7449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r ([0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7449
  | decide +kernel

theorem ok_root_7_2_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix7449 = some suffix7449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7449
  | decide +kernel

theorem ok_root_7_2_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix7449 = some suffix7450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r ([3528880140789104646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7450
  | decide +kernel

theorem ok_root_7_2_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix7450 = some suffix7450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7450
  | decide +kernel

theorem ok_root_7_2_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix7450 = some suffix7457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix7457
  | decide +kernel

theorem ok_root_7_2_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix7457 = some suffix7457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7457
  | decide +kernel

theorem ok_root_7_2_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix7457 = some suffix7458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7458
  | decide +kernel

theorem ok_root_7_2_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix7458 = some suffix7458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7458
  | decide +kernel

theorem ok_root_7_2_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix7458 = some suffix7459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.r.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r ([3074702262050930694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7459
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
