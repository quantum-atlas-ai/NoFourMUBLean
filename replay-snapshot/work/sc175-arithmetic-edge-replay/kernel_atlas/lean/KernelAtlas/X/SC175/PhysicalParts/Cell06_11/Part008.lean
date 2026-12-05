import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_11.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.l suffix8468 = some suffix8488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.l ([0, 9, 21, 9, 9, 9, 9, 21, 0, 9, 9, 1403, 9, 9, 1403, 463, 463, 9, 6599783962088870, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8488
  | decide +kernel

theorem ok_root_2_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.r suffix8488 = some suffix8489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.r ([6476857728463994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8489
  | decide +kernel

theorem ok_root_2_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.l suffix8489 = some suffix8490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.l ([1263586641270016018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8490
  | decide +kernel

theorem ok_root_2_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.r suffix8490 = some suffix8490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8490
  | decide +kernel

theorem ok_root_2_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.l suffix8490 = some suffix8597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.l ([0, 9, 9, 2775016255336225586, 1776083140989689014, 1271548436499406182, 9, 2271022072270429246, 2000590976862657710, 2190308839365024730, 1910954013164051470, 1537062932882093250, 1054857286589227978, 9, 9, 3422945315353794922, 3377707412340840498, 9, 9, 0, 9, 9, 9, 9, 9, 9, 463, 463, 9, 463, 463, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 463, 463, 9, 463, 463, 463, 463, 463, 0, 463, 9, 613390526084965478, 9, 463, 9, 463, 463, 463, 9, 461503276859090018, 0, 9, 2730068211201481666, 9, 9, 2919105089232706450, 851, 463, 9, 2298272059257527374, 851, 851, 851, 2505138849697504302, 3153291986690120370, 3189030830383045306, 9, 9, 3279067664235895514, 3341792938484046570, 9, 3279094009674340978, 463, 463, 851, 463, 851, 463, 851, 851, 0, 2162764474916805950, 2145035571716693174, 3278654715956566730, 9, 3305650071089224338, 3359798566770973290, 463, 463, 463, 167741493784613910, 463, 2774831872071441362, 13, 1357504184325289190, 798724304846361574] ++ tail) = some tail from by
      intro tail
      rfl) suffix8597
  | decide +kernel

theorem ok_root_2_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.r suffix8597 = some suffix8601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.r ([0, 113284881710791578, 730506728443118890, 1991091845559491018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8601
  | decide +kernel

theorem ok_root_2_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.l suffix8601 = some suffix8604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8604
  | decide +kernel

theorem ok_root_2_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.r suffix8604 = some suffix8605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.r ([1069300230812378546] ++ tail) = some tail from by
      intro tail
      rfl) suffix8605
  | decide +kernel

theorem ok_root_2_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.l suffix8605 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_2_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.r suffix8607 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_2_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.l suffix8607 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_2_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.r suffix8607 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_2_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.l suffix8607 = some suffix8729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.l ([0, 21, 1676951584518446422, 1077885375499738750, 1623207172844297438, 21, 871282360316862134, 0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 0, 463, 463, 463, 463, 463, 463, 463, 463, 943989440349543734, 21, 0, 463, 463, 851, 463, 851, 463, 851, 851, 463, 463, 463, 463, 463, 463, 851, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 0, 463, 463, 463, 1946851083024342406, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 1794361293390486622, 0, 463, 463, 9, 463, 1892676152258993510, 2154359018246642734, 463, 463, 21, 463, 463, 1515234924846652822, 21, 7523016087797374, 21, 21, 655197513308970862, 6969999571812038, 763644003395575382, 7259768826297926] ++ tail) = some tail from by
      intro tail
      rfl) suffix8729
  | decide +kernel

theorem ok_root_2_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.r suffix8729 = some suffix8735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.r ([0, 21, 159037758510343954, 6381194770390462, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8735
  | decide +kernel

theorem ok_root_2_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.l suffix8735 = some suffix8740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.l ([0, 1785687959341636562, 1173225236401757230, 844972258848939422, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8740
  | decide +kernel

theorem ok_root_2_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.r suffix8740 = some suffix8741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.r ([7383236910781922] ++ tail) = some tail from by
      intro tail
      rfl) suffix8741
  | decide +kernel

theorem ok_root_2_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.l suffix8741 = some suffix8813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.l ([0, 9, 1537506186392830778, 1055379580383236606, 9, 1579879469859309178, 882296516456273178, 0, 1403, 1403, 1403, 1403, 9, 9, 1403, 1403, 463, 463, 9, 9, 1403, 1403, 1403, 1403, 9, 9, 1403, 1403, 1403, 463, 1403, 1403, 0, 9, 463, 9, 1403, 1403, 2210471378344862702, 9, 1930900954205480010, 3465863707340128262, 3254089585376948230, 2309480201147462390, 0, 1403, 1403, 1403, 1403, 9, 9, 1403, 1403, 355, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 355, 1403, 3101867445081465198, 3093044963524792334, 0, 1403, 1403, 2732932915120148678, 1403, 2894627095817306670, 2786694842312404998] ++ tail) = some tail from by
      intro tail
      rfl) suffix8813
  | decide +kernel

theorem ok_root_2_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.r suffix8813 = some suffix8816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.r ([0, 6349180943057582, 2417088831602708486] ++ tail) = some tail from by
      intro tail
      rfl) suffix8816
  | decide +kernel

theorem ok_root_2_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.l suffix8816 = some suffix8817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.l ([2254852745156821542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8817
  | decide +kernel

theorem ok_root_2_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.r suffix8817 = some suffix8817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8817
  | decide +kernel

theorem ok_root_2_4_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix8818 = some suffix8819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l ([2059374541404345014] ++ tail) = some tail from by
      intro tail
      rfl) suffix8819
  | decide +kernel

theorem ok_root_2_4_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix8819 = some suffix8820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r ([4049490376973623302] ++ tail) = some tail from by
      intro tail
      rfl) suffix8820
  | decide +kernel

theorem ok_root_2_4_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix8820 = some suffix8821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8821
  | decide +kernel

theorem ok_root_2_4_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix8821 = some suffix8822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8822
  | decide +kernel

theorem ok_root_2_4_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix8822 = some suffix8823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l ([4246901530899059882] ++ tail) = some tail from by
      intro tail
      rfl) suffix8823
  | decide +kernel

theorem ok_root_2_4_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix8823 = some suffix8824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r ([4111794005255733998] ++ tail) = some tail from by
      intro tail
      rfl) suffix8824
  | decide +kernel

theorem ok_root_2_4_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix8824 = some suffix8825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8825
  | decide +kernel

theorem ok_root_2_4_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix8825 = some suffix8826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r ([4220389952020783478] ++ tail) = some tail from by
      intro tail
      rfl) suffix8826
  | decide +kernel

theorem ok_root_2_4_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix8826 = some suffix8859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l ([0, 9, 9, 9, 9, 9, 463, 9, 9, 463, 463, 463, 463, 355, 463, 463, 463, 355, 1403, 9, 9, 355, 355, 9, 9, 355, 355, 9, 463, 355, 355, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8859
  | decide +kernel

theorem ok_root_2_4_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix8859 = some suffix8888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r ([0, 636242045612884802, 9, 910535527766745814, 486916181738865130, 9, 463, 463, 463, 6353871415661366, 463, 463, 463, 463, 910869010503176622, 487284780127969442, 9, 4571864029666361350, 4184783622981595142, 4464379269822316550, 4104197418724769798, 463, 463, 463, 69346894147928378, 355, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8888
  | decide +kernel

theorem ok_root_2_4_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix8888 = some suffix8905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8905
  | decide +kernel

theorem ok_root_2_4_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix8905 = some suffix8915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r ([0, 9, 9, 9, 9, 9, 9, 9, 578332967201243382, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8915
  | decide +kernel

theorem ok_root_2_4_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix8915 = some suffix8948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l ([0, 3859873274720688330, 3949664187126683658, 9, 9, 3841577847542077778, 3751506095085467818, 9, 3985692975631079474, 355, 463, 463, 463, 463, 463, 851, 463, 355, 355, 9, 4607734120130388726, 355, 355, 4562241113666565522, 4562153495864472698, 355, 355, 355, 463, 355, 355, 851, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8948
  | decide +kernel

theorem ok_root_2_4_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix8948 = some suffix8975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r ([0, 3841578164783290162, 4183851239169463898, 3679448745387177978, 3886614083957061490, 463, 463, 463, 463, 463, 463, 463, 463, 4571161123690046046, 4526125560386691382, 4607646596649935270, 4607576708192002126, 4147822994713666762, 4481089045569979278, 355, 463, 463, 463, 355, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8975
  | decide +kernel

theorem ok_root_2_4_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix8975 = some suffix9000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 851, 3360545230175607162, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4103559643203704266, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9000
  | decide +kernel

theorem ok_root_2_4_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix9000 = some suffix9019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r ([0, 9, 9, 938493703278707418, 559980666434048522, 9, 3490736649606797594, 825293427793920374, 9, 9, 1, 463, 852657235680698462, 9, 9, 4607400332434969494, 4607260255424520678, 9, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9019
  | decide +kernel

theorem ok_root_2_4_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix9019 = some suffix9020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l ([3870405538758574086] ++ tail) = some tail from by
      intro tail
      rfl) suffix9020
  | decide +kernel

theorem ok_root_2_4_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix9020 = some suffix9021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r ([3600181288401494022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9021
  | decide +kernel

theorem ok_root_2_4_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix9021 = some suffix9022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9022
  | decide +kernel

theorem ok_root_2_4_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix9022 = some suffix9022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9022
  | decide +kernel

theorem ok_root_2_4_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix9022 = some suffix9023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l ([4409787125564891142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9023
  | decide +kernel

theorem ok_root_2_4_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix9023 = some suffix9024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9024
  | decide +kernel

theorem ok_root_2_4_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix9024 = some suffix9025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9025
  | decide +kernel

theorem ok_root_2_4_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix9025 = some suffix9025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9025
  | decide +kernel

theorem ok_root_2_4_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix9025 = some suffix9058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l ([0, 355, 355, 9, 9, 355, 355, 9, 4149751478814711814, 355, 355, 3335680792346190438, 3371885510924206206, 355, 355, 355, 355, 355, 355, 9, 1, 355, 355, 355, 1, 355, 355, 355, 3362782043614384134, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix9058
  | decide +kernel

theorem ok_root_2_4_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix9058 = some suffix9082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r ([0, 3582676556137598982, 1, 355, 3780211275535339526, 1, 355, 2948241002776752166, 3191724448322695174, 3020535426377715718, 355, 463, 463, 463, 1, 355, 1, 355, 3065308179106525190, 3218623278305685510, 355, 355, 355, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9082
  | decide +kernel

theorem ok_root_2_4_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix9082 = some suffix9083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l ([3547218213993881606] ++ tail) = some tail from by
      intro tail
      rfl) suffix9083
  | decide +kernel

theorem ok_root_2_4_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix9083 = some suffix9088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r ([0, 3218895064888369302, 3664136242585124870, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9088
  | decide +kernel

theorem ok_root_2_4_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix9088 = some suffix9121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l ([0, 355, 355, 355, 4572316376037015558, 355, 355, 4607795761123893902, 1, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix9121
  | decide +kernel

theorem ok_root_2_4_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix9121 = some suffix9144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r ([0, 355, 1, 355, 1, 355, 355, 355, 463, 355, 355, 355, 463, 355, 1, 355, 355, 355, 1, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix9144
  | decide +kernel

theorem ok_root_2_4_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix9144 = some suffix9145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l ([4095664342054141958] ++ tail) = some tail from by
      intro tail
      rfl) suffix9145
  | decide +kernel

theorem ok_root_2_4_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix9145 = some suffix9159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r ([0, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9159
  | decide +kernel

theorem ok_root_2_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.l suffix8817 = some suffix9159 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.l suffix8818 = some suffix9159
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9019)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_2_4_3_b20_b0
            · exact ok_root_2_4_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
            · exact ok_root_2_4_3_b20_b2
            · exact ok_root_2_4_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8823)
            · exact ok_root_2_4_3_b20_b4
            · exact ok_root_2_4_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
            · exact ok_root_2_4_3_b20_b6
            · exact ok_root_2_4_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
            · exact ok_root_2_4_3_b20_b8
            · exact ok_root_2_4_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
            · exact ok_root_2_4_3_b20_b10
            · exact ok_root_2_4_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_2_4_3_b20_b12
            · exact ok_root_2_4_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_2_4_3_b20_b14
            · exact ok_root_2_4_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_2_4_3_b20_b16
            · exact ok_root_2_4_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9022)
            · exact ok_root_2_4_3_b20_b18
            · exact ok_root_2_4_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9023)
            · exact ok_root_2_4_3_b20_b20
            · exact ok_root_2_4_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
            · exact ok_root_2_4_3_b20_b22
            · exact ok_root_2_4_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_2_4_3_b20_b24
            · exact ok_root_2_4_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9083)
            · exact ok_root_2_4_3_b20_b26
            · exact ok_root_2_4_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_2_4_3_b20_b28
            · exact ok_root_2_4_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9145)
            · exact ok_root_2_4_3_b20_b30
            · exact ok_root_2_4_3_b20_b31

theorem ok_root_2_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.r suffix9159 = some suffix9168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.r ([0, 5488233458258242, 254038820112048322, 995920039346299462, 717206851970277382, 2947705094205509638, 1, 3464704961977708550, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9168
  | decide +kernel

theorem ok_root_2_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.l suffix9168 = some suffix9177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.l ([0, 9, 9, 9, 1402817115795997058, 9, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9177
  | decide +kernel

theorem ok_root_2_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.r suffix9177 = some suffix9180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.r ([0, 3145098271892324630, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9180
  | decide +kernel

theorem ok_root_2_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.l suffix9180 = some suffix9259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.l ([0, 21, 0, 1403, 463, 463, 463, 463, 463, 463, 463, 1403, 1403, 463, 463, 1403, 463, 1403, 1403, 463, 463, 463, 463, 0, 463, 463, 463, 463, 463, 463, 1134234213241604258, 21, 8397144593763162, 21, 1382204870478714226, 0, 1403, 1403, 355, 463, 1403, 1403, 1403, 1403, 463, 463, 1670312101671274130, 463, 1403, 1403, 355, 355, 2633739374267572966, 1403, 1403, 1403, 355, 1403, 2120610491539522634, 1403, 0, 463, 1403, 1403, 463, 463, 463, 1403, 1403, 1403, 1403, 1403, 1403, 2102393783271974026, 1598571166748340854, 468370382071789442, 90068961411880714, 1116606841840510690, 504399350788978274] ++ tail) = some tail from by
      intro tail
      rfl) suffix9259
  | decide +kernel

theorem ok_root_2_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.r suffix9259 = some suffix9263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.r ([0, 21, 1282758057809408950, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9263
  | decide +kernel

theorem ok_root_2_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.l suffix9263 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.l ([521868007117940090] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_2_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.r suffix9264 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_2_4_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l suffix9265 = some suffix9298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l ([0, 463, 463, 463, 463, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 355, 463, 463, 355, 355, 355, 463, 355, 355, 463, 463, 355, 355, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9298
  | decide +kernel

theorem ok_root_2_4_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r suffix9298 = some suffix9329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 463, 463, 463, 463, 463, 463, 463, 355, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9329
  | decide +kernel

theorem ok_root_2_4_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l suffix9329 = some suffix9354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l ([0, 9, 463, 463, 463, 9, 9, 463, 463, 463, 463, 9, 463, 9, 463, 463, 463, 9, 9, 463, 463, 463, 463, 9, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9354
  | decide +kernel

theorem ok_root_2_4_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r suffix9354 = some suffix9371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r ([0, 463, 463, 463, 9, 463, 463, 463, 463, 463, 463, 9, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9371
  | decide +kernel

theorem ok_root_2_4_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l suffix9371 = some suffix9404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l ([0, 355, 355, 463, 463, 355, 463, 463, 463, 355, 463, 463, 463, 463, 463, 463, 463, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix9404
  | decide +kernel

theorem ok_root_2_4_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r suffix9404 = some suffix9437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 463, 463, 463, 355, 463, 463, 463, 355, 463, 463, 463, 355, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9437
  | decide +kernel

theorem ok_root_2_4_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l suffix9437 = some suffix9470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l ([0, 463, 463, 9, 9, 851, 463, 851, 851, 463, 463, 9, 463, 463, 463, 851, 463, 463, 463, 9, 9, 463, 463, 851, 1483996112268825162, 463, 463, 2353711837063305586, 463, 463, 463, 851, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9470
  | decide +kernel

theorem ok_root_2_4_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r suffix9470 = some suffix9503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r ([0, 463, 463, 9, 146440861324948094, 463, 463, 781303333378274006, 357767563118903802, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9503
  | decide +kernel

theorem ok_root_2_4_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l suffix9503 = some suffix9532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9532
  | decide +kernel

theorem ok_root_2_4_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r suffix9532 = some suffix9543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9543
  | decide +kernel

theorem ok_root_2_4_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l suffix9543 = some suffix9544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l ([8607697911204886] ++ tail) = some tail from by
      intro tail
      rfl) suffix9544
  | decide +kernel

theorem ok_root_2_4_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r suffix9544 = some suffix9549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r ([0, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9549
  | decide +kernel

theorem ok_root_2_4_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l suffix9549 = some suffix9582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 355, 463, 463, 355, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9582
  | decide +kernel

theorem ok_root_2_4_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r suffix9582 = some suffix9613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r ([0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 463, 463, 463, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix9613
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
