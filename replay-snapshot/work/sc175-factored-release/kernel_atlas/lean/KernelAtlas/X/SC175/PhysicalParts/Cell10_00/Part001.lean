import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_10 : run_root_2_7 T5_10 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix24 = some suffix820 := by
  have h12 : allH [] run_root_2_7 suffix820 = some suffix820 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_0 T3_2 T4_8 v

theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix820 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_2 ([0, 1471960248105130490, 8133948628307174, 1642125864470584694, 0, 1098117636006608206, 270211630545071302, 8388495157435822, 2110772423623564026, 0, 1940026702978537938, 479, 1462785983212149706, 479, 2417131186675398874, 479, 2065859426623470210, 479, 1742017852721064346, 1634089791070546138, 2192127126915991730, 2120197075984000994, 1813952301775010386, 1688018637682887058, 199, 199, 1089031417943514422, 479, 199, 199, 1894643716464122730, 479, 199, 199, 693162924969647366, 333235594124774494, 199, 199, 1525809955356638042, 1273924966518196890, 1561263595965127846, 503783703718190558, 1633834704833583794, 1381932192461588874, 21, 314342707264839678, 8309630096190862, 7940821195541934, 0, 199, 199, 1714095948247866614, 1354080502365035950, 199, 199, 2173199201779850246, 199, 1471507670220561614, 199, 665737265313488558, 199, 199, 671, 199, 199, 199, 1605790101256805774, 199, 199, 199, 671, 199, 199, 199, 199, 199, 199, 671, 199, 0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1335750071295155622, 7922860656230262, 8449556774825510, 8414908293123166, 647933414733258206, 8976643823176798, 21, 8230276900924726, 7681698075311190, 8246997494746050] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.l suffix943 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.r suffix943 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.l suffix943 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.r suffix943 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.l suffix943 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.l ([0, 17, 1931336162545108714, 1571681510504531066, 441348511109417626, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.r suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.r ([153120233131045774] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.l suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.l ([7923538717166042] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.r suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.l suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.r suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.l suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.r suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.l suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.r suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.l suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.r suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.l suffix951 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.l ([0, 17, 8125821313813378, 8143816589720210] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.r suffix955 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.r ([8029892380924402] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.l suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.r suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_2_8_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix957 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l ([117090109394102866] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_2_8_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix958 = some suffix959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r ([9004554673977466] ++ tail) = some tail from by
      intro tail
      rfl) suffix959
  | decide +kernel

theorem ok_root_2_8_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix959 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l ([8336241554557890] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_2_8_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix960 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_2_8_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix961 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_8_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix994 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_8_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix1017 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_8_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix1040 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_8_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_8_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_8_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_8_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_8_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l ([972614799217534986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_8_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix1061 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r ([774615371397379650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_2_8_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix1062 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l ([8739861903108882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_2_8_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r ([8670175069669762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_2_8_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix1064 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l ([0, 1011, 1011, 1011, 1011, 1011, 479, 1011, 479, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_2_8_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r ([8372394657175970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_2_8_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l ([7976365448227834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_2_8_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r ([8020697409219282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_2_8_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix1098 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l ([0, 199, 479, 479, 479, 199, 199, 199, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_2_8_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix1131 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 479, 479, 479, 479, 199, 479, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_2_8_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix1164 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l ([0, 479, 479, 8011138291133870, 479, 479, 479, 479, 479, 8380024484637838, 479, 21, 479, 479, 479, 479, 479, 1011, 479, 7769752036068798, 479, 199, 479, 479, 479, 1011, 479, 21, 21, 199, 199, 7932119281651102, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_2_8_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix1197 = some suffix1230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix1230
  | decide +kernel

theorem ok_root_2_8_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix1230 = some suffix1231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l ([8389051751844602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1231
  | decide +kernel

theorem ok_root_2_8_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix1231 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r ([8380770329786858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_2_8_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix1232 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_2_8_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r ([8055564272454354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_2_8_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix1234 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l ([8942364268562882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_2_8_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix1235 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r ([8925595580422106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_2_8_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix1236 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l ([8230791291325306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_2_8_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r ([8240067595078186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.l suffix956 = some suffix1238 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.l suffix957 = some suffix1238
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_8_3_b20_b0
            · exact ok_root_2_8_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_8_3_b20_b2
            · exact ok_root_2_8_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_8_3_b20_b4
            · exact ok_root_2_8_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
            · exact ok_root_2_8_3_b20_b6
            · exact ok_root_2_8_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_8_3_b20_b8
            · exact ok_root_2_8_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_8_3_b20_b10
            · exact ok_root_2_8_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_2_8_3_b20_b12
            · exact ok_root_2_8_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_2_8_3_b20_b14
            · exact ok_root_2_8_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_2_8_3_b20_b16
            · exact ok_root_2_8_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_2_8_3_b20_b18
            · exact ok_root_2_8_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_2_8_3_b20_b20
            · exact ok_root_2_8_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_2_8_3_b20_b22
            · exact ok_root_2_8_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1231)
            · exact ok_root_2_8_3_b20_b24
            · exact ok_root_2_8_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_2_8_3_b20_b26
            · exact ok_root_2_8_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_2_8_3_b20_b28
            · exact ok_root_2_8_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_2_8_3_b20_b30
            · exact ok_root_2_8_3_b20_b31

theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.r suffix1238 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.r ([0, 801620762736718734, 8627361481627562, 512450355027957866, 17072224426252786, 872817361206089250, 251250600366700722, 728390319849445322, 260890383880263338, 8258131531733298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.l suffix1248 = some suffix1257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.l ([0, 8055102037552302, 8073097045469962, 7849242624797530, 7743475644198102, 7822931730516826, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1257
  | decide +kernel

theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.r suffix1257 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.r ([0, 17, 7898002793359946, 269040947612014914, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.l suffix1262 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.r suffix1262 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.l suffix1262 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.r suffix1262 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.l suffix1262 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.l ([0, 8915671281756634, 8898726797473930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.r suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.l suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.r suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_10 T2_0 T3_2 T4_8 T5_3 suffix942 = some suffix1265 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_2 T4_8 T5_3 suffix943 = some suffix1265
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix1265 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
