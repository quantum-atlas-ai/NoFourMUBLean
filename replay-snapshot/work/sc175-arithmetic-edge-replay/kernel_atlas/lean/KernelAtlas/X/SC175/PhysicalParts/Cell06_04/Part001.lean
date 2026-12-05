import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix24 = some suffix831 := by
  have h12 : allH [] run_root_2_3 suffix831 = some suffix831 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_4 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix831 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix831 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([0, 1025142176654303150, 2057278622311155690, 8230259544440750, 0, 152371510366052350, 1183536710076603838, 1098258192553667522, 358891464534851582, 0, 1007075396480409438, 859, 859, 859, 859, 859, 859, 859, 1371805196220374662, 1830961140461477254, 1335521724581551854, 1776654508558917126, 908136804752826286, 1398817920624107158, 859, 859, 859, 859, 751, 751, 859, 859, 1200940745851150006, 1822190989326949694, 629664650694238118, 859, 1164560671711436614, 751, 859, 859, 8063168321331038, 143513187672137726, 1052357322665369438, 1822138341399731662, 13, 8985611881967038, 1787256158899718242, 1634133771167049778, 0, 7975567933439838, 219, 8124903887933062, 859, 7707716341317590, 751, 7874627310358254, 859, 107186263563902974, 332409864993300478, 8590114180087718, 232896167812808702, 467004012043231230, 8001818907680686, 80147099266121726, 8168952896523814, 219, 8283121692274054, 859, 7874747359882934, 219, 8010889233477126, 859, 8423473236860638, 219, 8950384442912222, 8019462507601790, 751, 8168807035268758, 8405906678173374, 0, 219, 219, 859, 219, 219, 219, 859, 859, 219, 219, 859, 859, 751, 219, 859, 859, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 859, 219, 8353172785024462, 477210044209564658, 1364005754906819522, 2426345093521123378, 584830766815510526, 2020994739255811058, 13, 1696973059918367370, 1336465186829478690, 2714184043122035490] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.l suffix954 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.r suffix954 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.l suffix954 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.r suffix954 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.l suffix954 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.l ([0, 9, 2190721654265486638, 3198876751203670826, 1525181481306037910, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.r suffix960 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.r ([3986798384410216202] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.l suffix961 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.l ([2227548992598993386] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.r suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.l suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.r suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.l suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.r suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.l suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.r suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.l suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.r suffix962 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.l suffix962 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.l ([0, 9, 3128726315266884438, 3664390788125286654] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.r suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.r ([3727300445277884518] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.l suffix967 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.r suffix967 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_2_4_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix968 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([2714087458945644698] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_2_4_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix969 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([3816950243545072666] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_2_4_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix970 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([2327173542734145490] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_2_4_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix971 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_2_4_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix972 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 2154956456753896638, 2857165957661465354, 859, 9, 859, 2694720329799965698, 859, 859, 2335126666986134614, 9, 9, 9, 2235766498121489662, 2757884902044081098, 1939012226996247894, 2560218507220360146, 859, 859, 859, 859, 751, 859, 859, 859, 2551483596250553202, 3262718008581544154, 859, 2984109982670903346, 859, 3154148480788732570, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_2_4_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix1005 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([0, 9, 9, 3450854347724823090, 9, 3298333771480349058, 9, 9, 9, 3987340211881137554, 9, 3699804100013360338, 9, 263, 4607935983568032866, 859, 4473544116245242646, 9, 9, 3887865664043800570, 9, 3609354339321861922, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_4_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix1028 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([0, 859, 9, 859, 859, 859, 859, 1525304901284928998, 9, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_4_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix1051 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([0, 9, 9, 9, 9, 9, 9, 859, 9, 9, 9, 859, 4159065511320928838, 859, 9, 9, 859, 9, 859, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_4_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_4_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_4_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_4_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_4_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([2803491635474734010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_2_4_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix1072 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([3771263972041889810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_2_4_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix1073 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([2371954452602968738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_2_4_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix1074 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([3227216169255044882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_2_4_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix1075 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([0, 219, 219, 2597455491023947242, 9, 219, 219, 219, 859, 219, 9, 219, 219, 2615386326842271458, 3155554399344714986, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 3218727939070108486, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_2_4_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([3925362072219156638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_2_4_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([2669491094502696170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_2_4_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix1108 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([3353712782446690910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_2_4_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix1109 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_2_4_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix1142 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 4608880751535120470, 859, 4339244843552669702, 263, 263, 263, 263, 4266949841346085630, 9, 3817161332363191054, 9, 4374421081416590426, 4608467678902436470, 859, 4609073853600006398, 219, 4203926392182333446, 219, 3988149125000265734, 219, 263, 219, 263, 219, 4348102826810408966, 219, 4114319957195128838, 219, 4608828163720822822, 219, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_2_4_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix1175 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 219, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_2_4_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix1208 = some suffix1241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([0, 859, 3907347673759965358, 859, 9, 859, 859, 859, 859, 859, 9, 859, 9, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 3853436419442475110, 859, 3520354764836299110, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix1241
  | decide +kernel

theorem ok_root_2_4_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix1241 = some suffix1242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([3191583196187583786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1242
  | decide +kernel

theorem ok_root_2_4_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix1242 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([3736246072199414422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_2_4_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix1243 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_2_4_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix1244 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([3308632805699240854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_2_4_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix1245 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([3353369735614080746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_2_4_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix1246 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([4258091883397227222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_2_4_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix1247 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([2705317581557761786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_2_4_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix1248 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([3407536075800134666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.l suffix967 = some suffix1249 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.l suffix968 = some suffix1249
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
            · exact ok_root_2_4_7_b20_b0
            · exact ok_root_2_4_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_2_4_7_b20_b2
            · exact ok_root_2_4_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
            · exact ok_root_2_4_7_b20_b4
            · exact ok_root_2_4_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_2_4_7_b20_b6
            · exact ok_root_2_4_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_4_7_b20_b8
            · exact ok_root_2_4_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_4_7_b20_b10
            · exact ok_root_2_4_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_2_4_7_b20_b12
            · exact ok_root_2_4_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_2_4_7_b20_b14
            · exact ok_root_2_4_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_2_4_7_b20_b16
            · exact ok_root_2_4_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_2_4_7_b20_b18
            · exact ok_root_2_4_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_2_4_7_b20_b20
            · exact ok_root_2_4_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_2_4_7_b20_b22
            · exact ok_root_2_4_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
            · exact ok_root_2_4_7_b20_b24
            · exact ok_root_2_4_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_2_4_7_b20_b26
            · exact ok_root_2_4_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
            · exact ok_root_2_4_7_b20_b28
            · exact ok_root_2_4_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_2_4_7_b20_b30
            · exact ok_root_2_4_7_b20_b31

theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.r suffix1249 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.r ([0, 4608260824788394646, 4059915907381035518, 3997085904029999110, 3826370841020534806, 4329728114686681094, 3988157594709585926, 3924861398717427718, 4609065022803886142, 3907189343842460038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.l suffix1259 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.l ([0, 1597841091466275226, 2606185613088851522, 3002572748836594582, 1985177047368517338, 2885496750669120478, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.r suffix1268 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.r ([0, 9, 3493201225438064998, 3781159154575781894, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.l suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.r suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.l suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.r suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.l suffix1273 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.l ([0, 3389389736464349130, 3979027036098815194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.r suffix1276 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.l suffix1276 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.r suffix1276 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_6 T2_4 T3_2 T4_4 T5_7 suffix953 = some suffix1276 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_2 T4_4 T5_7 suffix954 = some suffix1276
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix1276 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix1277 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix1277 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix1277 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix831 = some suffix1277 := by
  have h12 : allH [] run_root_2_4 suffix1277 = some suffix1277 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
