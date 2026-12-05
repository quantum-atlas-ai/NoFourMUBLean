import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_11.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix7917 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix342 = some suffix7918 := by
  have h12 : allH [] run_root_2_3 suffix7918 = some suffix7918 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_11 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix7918 = some suffix7918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7918
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix7918 = some suffix7919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7919
  | decide +kernel

theorem ok_root_2_4_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.l suffix7920 = some suffix7921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.l ([2389256874735655874] ++ tail) = some tail from by
      intro tail
      rfl) suffix7921
  | decide +kernel

theorem ok_root_2_4_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.r suffix7921 = some suffix7929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.r ([0, 9, 9, 9, 9, 9, 9, 1912042895268354834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7929
  | decide +kernel

theorem ok_root_2_4_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.l suffix7929 = some suffix7929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7929
  | decide +kernel

theorem ok_root_2_4_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.r suffix7929 = some suffix7929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7929
  | decide +kernel

theorem ok_root_2_4_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.l suffix7929 = some suffix7930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.l ([2757814533358623698] ++ tail) = some tail from by
      intro tail
      rfl) suffix7930
  | decide +kernel

theorem ok_root_2_4_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.r suffix7930 = some suffix7947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.r ([0, 9, 9, 9, 2109437233776827470, 5, 2460322549666421762, 9, 9, 9, 3288320742130719258, 9, 2433660802046106482, 9, 2838615778817743730, 2775380863716694874, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7947
  | decide +kernel

theorem ok_root_2_4_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.l suffix7947 = some suffix7947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7947
  | decide +kernel

theorem ok_root_2_4_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.r suffix7947 = some suffix7948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.r ([2326049528878209434] ++ tail) = some tail from by
      intro tail
      rfl) suffix7948
  | decide +kernel

theorem ok_root_2_4_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.l suffix7948 = some suffix7948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7948
  | decide +kernel

theorem ok_root_2_4_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.r suffix7948 = some suffix7951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.r ([0, 1507105716379491638, 710241398657719790] ++ tail) = some tail from by
      intro tail
      rfl) suffix7951
  | decide +kernel

theorem ok_root_2_4_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.l suffix7951 = some suffix7951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7951
  | decide +kernel

theorem ok_root_2_4_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.r suffix7951 = some suffix7951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7951
  | decide +kernel

theorem ok_root_2_4_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.l suffix7951 = some suffix7952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.l ([2307938312611961966] ++ tail) = some tail from by
      intro tail
      rfl) suffix7952
  | decide +kernel

theorem ok_root_2_4_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.r suffix7952 = some suffix7968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.r ([0, 1506324362431569262, 2046308034606537910, 1542239162143350142, 2091853242639064222, 1614524647724817726, 1659911989780028566, 2469646004584979502, 2235379873872878710, 2424926349958323170, 2181696948975705090, 1479733137704492494, 583798527310700350, 2055631463772069094, 1596308539876318630, 1569612019806510382] ++ tail) = some tail from by
      intro tail
      rfl) suffix7968
  | decide +kernel

theorem ok_root_2_4_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.l suffix7968 = some suffix7968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7968
  | decide +kernel

theorem ok_root_2_4_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.r suffix7968 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.r ([1470875815779507074] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_4_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.l suffix7969 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.l ([2875979378584201170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_2_4_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.r suffix7970 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.r ([0, 9, 9, 9, 2038960758911321938, 9, 2479865076771014474, 9, 3736210888246976590, 2525384702595515514, 3047388843408868610, 2993503977479775038, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_2_4_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.l suffix7983 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_2_4_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.r suffix7983 = some suffix7984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.r ([2714359965931168778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7984
  | decide +kernel

theorem ok_root_2_4_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.l suffix7984 = some suffix7985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.l ([3465098353627928826] ++ tail) = some tail from by
      intro tail
      rfl) suffix7985
  | decide +kernel

theorem ok_root_2_4_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.r suffix7985 = some suffix8100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.r ([0, 9, 3644838409933895066, 9, 9, 4004146500514256602, 9, 3091449401605306650, 0, 9, 9, 9, 9, 9, 9, 9, 463, 9, 9, 9, 355, 9, 9, 355, 355, 9, 355, 355, 9, 355, 355, 9, 9, 355, 355, 9, 9, 9, 9, 3360874585447733786, 0, 9, 9, 9, 9, 9, 3706777430019545522, 9, 9, 851, 355, 9, 851, 851, 851, 851, 851, 355, 355, 9, 9, 4211083462263707706, 355, 9, 9, 355, 355, 9, 9, 355, 355, 9, 851, 9, 3271250884532983858, 9, 4275737567671992326, 4607918623327560038, 3636762432603841738, 0, 355, 355, 9, 9, 355, 355, 9, 9, 355, 355, 9, 9, 355, 355, 9, 355, 355, 355, 9, 355, 355, 9, 355, 355, 9, 3502331570535498110, 355, 355, 9, 355, 3484114862389207742, 3942040603399566890, 4293044529332978502, 9, 3906644742826738454] ++ tail) = some tail from by
      intro tail
      rfl) suffix8100
  | decide +kernel

theorem ok_root_2_4_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.l suffix8100 = some suffix8100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8100
  | decide +kernel

theorem ok_root_2_4_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.r suffix8100 = some suffix8101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.r ([3128269829817180990] ++ tail) = some tail from by
      intro tail
      rfl) suffix8101
  | decide +kernel

theorem ok_root_2_4_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.l suffix8101 = some suffix8102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.l ([2380759341257607698] ++ tail) = some tail from by
      intro tail
      rfl) suffix8102
  | decide +kernel

theorem ok_root_2_4_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.r suffix8102 = some suffix8115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.r ([0, 1161176645774575994, 1993775229474626162, 1354629120156551722, 1786860335074265362, 1143021510278913166, 8721445942594846, 1904165030768223850, 2507203178569549554, 2210269068171543994, 2399314699496932818, 1921994711638018258, 1291992140777654330] ++ tail) = some tail from by
      intro tail
      rfl) suffix8115
  | decide +kernel

theorem ok_root_2_4_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.l suffix8115 = some suffix8115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8115
  | decide +kernel

theorem ok_root_2_4_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.r suffix8115 = some suffix8115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8115
  | decide +kernel

theorem ok_root_2_4_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.l suffix8115 = some suffix8116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.l ([2965708581837601786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8116
  | decide +kernel

theorem ok_root_2_4_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l suffix8117 = some suffix8118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l ([2470374702284266282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8118
  | decide +kernel

theorem ok_root_2_4_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r suffix8118 = some suffix8151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r ([0, 2200308352712629114, 463, 9, 463, 2533003550162688914, 355, 9, 463, 1534188921154485566, 463, 9, 463, 463, 463, 2056193302033603670, 463, 355, 355, 9, 9, 355, 355, 9, 463, 1885706671205464818, 355, 2029935976562588186, 463, 355, 355, 2362639923020225138, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8151
  | decide +kernel

theorem ok_root_2_4_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l suffix8151 = some suffix8152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8152
  | decide +kernel

theorem ok_root_2_4_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r suffix8152 = some suffix8153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r ([2164657375377332626] ++ tail) = some tail from by
      intro tail
      rfl) suffix8153
  | decide +kernel

theorem ok_root_2_4_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l suffix8153 = some suffix8154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l ([2820891144806734698] ++ tail) = some tail from by
      intro tail
      rfl) suffix8154
  | decide +kernel

theorem ok_root_2_4_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r suffix8154 = some suffix8187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r ([0, 851, 355, 851, 463, 851, 463, 851, 851, 851, 463, 851, 463, 851, 463, 851, 463, 355, 355, 9, 355, 355, 355, 851, 851, 355, 355, 851, 463, 355, 355, 851, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8187
  | decide +kernel

theorem ok_root_2_4_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l suffix8187 = some suffix8188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l ([2812358376497879762] ++ tail) = some tail from by
      intro tail
      rfl) suffix8188
  | decide +kernel

theorem ok_root_2_4_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r suffix8188 = some suffix8189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r ([2632214537490782786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8189
  | decide +kernel

theorem ok_root_2_4_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l suffix8189 = some suffix8190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l ([1651229614648909166] ++ tail) = some tail from by
      intro tail
      rfl) suffix8190
  | decide +kernel

theorem ok_root_2_4_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r suffix8190 = some suffix8221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r ([0, 755519167112683262, 463, 980821924533968358, 463, 1461806536975195630, 463, 1498089987160153486, 463, 98328027351687166, 463, 827168442485317430, 463, 863451866908860118, 463, 1017070323231046942, 463, 1390781062510844810, 463, 1570208904900525398, 355, 1741547665872985094, 463, 8835709670948694, 463, 684111745065475334, 8976541112520054, 163, 463, 971920183906229734, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8221
  | decide +kernel

theorem ok_root_2_4_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l suffix8221 = some suffix8221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8221
  | decide +kernel

theorem ok_root_2_4_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r suffix8221 = some suffix8222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r ([1052967333473655870] ++ tail) = some tail from by
      intro tail
      rfl) suffix8222
  | decide +kernel

theorem ok_root_2_4_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l suffix8222 = some suffix8223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l ([2280872554203716758] ++ tail) = some tail from by
      intro tail
      rfl) suffix8223
  | decide +kernel

theorem ok_root_2_4_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r suffix8223 = some suffix8256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r ([0, 851, 463, 851, 463, 851, 463, 851, 463, 851, 463, 851, 463, 851, 463, 851, 463, 851, 355, 851, 463, 851, 355, 851, 463, 163, 463, 1543117170135801222, 463, 851, 463, 851, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix8256
  | decide +kernel

theorem ok_root_2_4_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l suffix8256 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l ([2263297415152933910] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_2_4_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r suffix8257 = some suffix8258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r ([1750098245570272366] ++ tail) = some tail from by
      intro tail
      rfl) suffix8258
  | decide +kernel

theorem ok_root_2_4_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l suffix8258 = some suffix8259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l ([3020191324227995434] ++ tail) = some tail from by
      intro tail
      rfl) suffix8259
  | decide +kernel

theorem ok_root_2_4_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r suffix8259 = some suffix8292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r ([0, 355, 355, 9, 2777419156488504674, 355, 355, 9, 355, 355, 355, 2399239933099755386, 2192281058225743594, 355, 355, 2741188075518437314, 355, 355, 355, 3074603955152577546, 355, 355, 355, 355, 355, 355, 355, 2687496697220744522, 2561585023444993138, 163, 355, 3011509580071732482, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix8292
  | decide +kernel

theorem ok_root_2_4_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l suffix8292 = some suffix8293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l ([2903344024227669674] ++ tail) = some tail from by
      intro tail
      rfl) suffix8293
  | decide +kernel

theorem ok_root_2_4_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r suffix8293 = some suffix8294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r ([2768420753310065970] ++ tail) = some tail from by
      intro tail
      rfl) suffix8294
  | decide +kernel

theorem ok_root_2_4_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l suffix8294 = some suffix8295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l ([3460577428102445138] ++ tail) = some tail from by
      intro tail
      rfl) suffix8295
  | decide +kernel

theorem ok_root_2_4_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r suffix8295 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 3716895952431667114, 355, 355, 355, 3037801695255607378, 355, 355, 355, 851, 355, 355, 355, 355, 355, 355, 355, 355, 355, 163, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_2_4_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l suffix8328 = some suffix8329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l ([3317130176160929586] ++ tail) = some tail from by
      intro tail
      rfl) suffix8329
  | decide +kernel

theorem ok_root_2_4_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r suffix8329 = some suffix8358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r ([0, 9, 9, 9, 9, 3699224288017806914, 9, 2984030886553253866, 2948133945030485794, 9, 9, 3226689202972776570, 851, 9, 3154956763729278834, 9, 3817222905106670150, 9, 9, 4194901189430125166, 9, 3281496859538359594, 3272612805426914294, 9, 3119560786756584602, 3600751365209572730, 3771958416714957766, 9, 3547059704114447402] ++ tail) = some tail from by
      intro tail
      rfl) suffix8358
  | decide +kernel

theorem ok_root_2_4_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l suffix8358 = some suffix8359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l ([2263982410805930378] ++ tail) = some tail from by
      intro tail
      rfl) suffix8359
  | decide +kernel

theorem ok_root_2_4_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r suffix8359 = some suffix8392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r ([0, 163, 355, 1886106652375500994, 1544132147598420082, 163, 163, 2147064742513989954, 463, 163, 163, 1327959365626874378, 810458824532953618, 163, 163, 1498911433873677002, 463, 163, 163, 2264373836417885818, 2048456140746286546, 163, 163, 2525384702963746410, 355, 163, 163, 1814242571998734242, 1463296052284532538, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix8392
  | decide +kernel

theorem ok_root_2_4_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l suffix8392 = some suffix8393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l ([2381172757914658898] ++ tail) = some tail from by
      intro tail
      rfl) suffix8393
  | decide +kernel

theorem ok_root_2_4_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r suffix8393 = some suffix8394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r ([2003209038629554026] ++ tail) = some tail from by
      intro tail
      rfl) suffix8394
  | decide +kernel

theorem ok_root_2_4_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l suffix8394 = some suffix8395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l ([2812542643538746026] ++ tail) = some tail from by
      intro tail
      rfl) suffix8395
  | decide +kernel

theorem ok_root_2_4_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r suffix8395 = some suffix8428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r ([0, 163, 163, 2506755025196825050, 355, 163, 355, 851, 355, 163, 163, 1831681119402474394, 463, 163, 163, 771, 463, 163, 163, 2921358422971819658, 355, 163, 163, 771, 355, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix8428
  | decide +kernel

theorem ok_root_2_4_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l suffix8428 = some suffix8429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l ([2777111413910026530] ++ tail) = some tail from by
      intro tail
      rfl) suffix8429
  | decide +kernel

theorem ok_root_2_4_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r suffix8429 = some suffix8462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r ([0, 2525006626160351538, 2309106368294877370, 9, 2354159956587063386, 851, 851, 2767893374710634818, 851, 1957953140716886690, 1543956226299116138, 2066039531581135330, 1778046649773517210, 2299624729788832530, 851, 2317867534659336818, 851, 2831391983356315250, 2714491906873460090, 2777392768175646346, 2687461512974263754, 3200256290606556866, 3209465653905188178, 3083382456474338978, 3029471202198947234, 2363277106711324586, 2120364201542018794, 2399297107545106306, 2219355432405559018, 771, 771, 2642284779547068354, 2489364702163404538] ++ tail) = some tail from by
      intro tail
      rfl) suffix8462
  | decide +kernel

theorem ok_root_2_4_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.r suffix8116 = some suffix8462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.r suffix8117 = some suffix8462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
            · exact ok_root_2_4_2_b29_b0
            · exact ok_root_2_4_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
            · exact ok_root_2_4_2_b29_b2
            · exact ok_root_2_4_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8154)
            · exact ok_root_2_4_2_b29_b4
            · exact ok_root_2_4_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
            · exact ok_root_2_4_2_b29_b6
            · exact ok_root_2_4_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_2_4_2_b29_b8
            · exact ok_root_2_4_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_2_4_2_b29_b10
            · exact ok_root_2_4_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
            · exact ok_root_2_4_2_b29_b12
            · exact ok_root_2_4_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8257)
            · exact ok_root_2_4_2_b29_b14
            · exact ok_root_2_4_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_2_4_2_b29_b16
            · exact ok_root_2_4_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
            · exact ok_root_2_4_2_b29_b18
            · exact ok_root_2_4_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
            · exact ok_root_2_4_2_b29_b20
            · exact ok_root_2_4_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8329)
            · exact ok_root_2_4_2_b29_b22
            · exact ok_root_2_4_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8359)
            · exact ok_root_2_4_2_b29_b24
            · exact ok_root_2_4_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8393)
            · exact ok_root_2_4_2_b29_b26
            · exact ok_root_2_4_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8395)
            · exact ok_root_2_4_2_b29_b28
            · exact ok_root_2_4_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
            · exact ok_root_2_4_2_b29_b30
            · exact ok_root_2_4_2_b29_b31

theorem ok_root_2_4_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.l suffix8462 = some suffix8462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8462
  | decide +kernel

theorem ok_root_2_4_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.r suffix8462 = some suffix8467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.r ([0, 9, 1831505635628489586, 3191521675746518274, 2480370697240905498] ++ tail) = some tail from by
      intro tail
      rfl) suffix8467
  | decide +kernel

theorem ok_root_2_4_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_2.v) T1_6 T2_11 T3_2 T4_4 T5_2 suffix7919 = some suffix8467 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_2 T4_4 T5_2 suffix7920 = some suffix8467
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7921)
            · exact ok_root_2_4_2_b0
            · exact ok_root_2_4_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_2_4_2_b2
            · exact ok_root_2_4_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_2_4_2_b4
            · exact ok_root_2_4_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_2_4_2_b6
            · exact ok_root_2_4_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
            · exact ok_root_2_4_2_b8
            · exact ok_root_2_4_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
            · exact ok_root_2_4_2_b10
            · exact ok_root_2_4_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_2_4_2_b12
            · exact ok_root_2_4_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_2_4_2_b14
            · exact ok_root_2_4_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_4_2_b16
            · exact ok_root_2_4_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_2_4_2_b18
            · exact ok_root_2_4_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
            · exact ok_root_2_4_2_b20
            · exact ok_root_2_4_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_2_4_2_b22
            · exact ok_root_2_4_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
            · exact ok_root_2_4_2_b24
            · exact ok_root_2_4_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
            · exact ok_root_2_4_2_b26
            · exact ok_root_2_4_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
            · exact ok_root_2_4_2_b28
            · exact ok_root_2_4_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_2_4_2_b30
            · exact ok_root_2_4_2_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
