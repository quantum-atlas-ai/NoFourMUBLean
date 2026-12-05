import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix1869 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_9 ([0, 3019821887302322794, 3353573251165985778, 3655058133258975842, 3056396041434565114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix1874 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix1874 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix70 = some suffix1874 := by
  have h12 : allH [] run_root_2_1 suffix1874 = some suffix1874 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

theorem ok_root_2_2 : run_root_2 T4_2 suffix1874 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([1750913024764506118, 0, 854488587666714678, 2065702843556360198, 620727175288452146, 1562156312039313414, 0, 2056333042514171010, 2758516351963809770, 0, 2343764859682967558, 3046070628188577798, 3127408615240622086, 3961505364618641414, 2083039136326414342, 3010691543841632390, 2488486754411188230, 3190994742752952326, 0, 3726025562551247486, 4023369060441055262, 4473693289049539382, 3474509528364827850, 13, 3988069419650916886, 4033043842920555946, 2011569724398262122, 13, 0, 1732505015223841070, 2650966522598483114, 2318079223756533766, 3083655134391054854, 2786668246956066138, 0, 13, 3434636837986256250, 13, 0, 3398009906846984234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix1914 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix1914 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix1914 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix1914 = some suffix1915 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([2183293207224737798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1915
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1915 = some suffix1918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1918
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1918 = some suffix1918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1918
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1918 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1919 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1921 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([3789114908424019302, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix62 = some suffix1923 := by
  have h12 : allH [] run_root_2 suffix1923 = some suffix1923 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add v.v) T1_9 T2_9 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1923 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add T4_1.v).add v.v) T1_9 T2_9 T3_3 T4_1 v

theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix1925 = some suffix1929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_7 ([0, 1905021200122994862, 2291239564203515910, 2094162626458644486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1929
  | decide +kernel

theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.l suffix1930 = some suffix1930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1930
  | decide +kernel

theorem ok_root_3_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.r suffix1930 = some suffix1930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1930
  | decide +kernel

theorem ok_root_3_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.l suffix1930 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.l ([3372401734916644870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.r suffix1931 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.l suffix1931 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.r suffix1931 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.l suffix1931 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.r suffix1931 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_3_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.l suffix1931 = some suffix1976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.l ([0, 3485783733466088086, 4467514988797367770, 2724456042582244366, 1977079408700576282, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3990187698332955922, 17, 1796749583458789482, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 2994662880534817162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1976
  | decide +kernel

theorem ok_root_3_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.r suffix1976 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.r ([0, 4160328955351537858, 3381294969925934166, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3916629040676477554, 4034167468694968458, 5, 3102748781964500606, 3575854891887025310, 3890402960210926782, 3882100147290700770, 3872265910186154994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_3_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.l suffix2012 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.l ([0, 3363029764056014854, 4610873508032876590, 3853323525999632390, 0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 0, 95, 95, 1247, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1247, 95, 95, 95, 1247, 95, 95, 95, 1247, 95, 95, 95, 95, 95, 95, 95, 1247, 95, 1, 0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 95, 1247, 1247, 3781803497596911622, 1, 3463264988265759086, 4251394163088671818, 1, 4322616077950164998, 2058142848702677502, 0, 95, 95, 1247, 95, 1247, 95, 1247, 95, 95, 95, 1247, 95, 95, 95, 1247, 95, 95, 1247, 1247, 95, 1247, 1247, 1247, 95, 1247, 95, 1247, 95, 1247, 95, 2534217993360941062, 0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 2823755102880817398, 3629898826478306190, 1, 3556675640027684870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_3_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.r suffix2141 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.r ([0, 4610437839443064042, 4609945190190383486, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 4600903020643882938, 0, 1247, 95, 1247, 1247, 95, 95, 1247, 1247, 95, 95, 1247, 1247, 95, 95, 1247, 1247, 1247, 95, 1247, 1247, 95, 95, 1247, 1247, 95, 95, 1247, 1247, 4609373555837924434, 4611222898068217878, 4546904342174635730, 4249332825097396230, 4609488424478135094, 4611285897127032698, 4610626113764459462, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 4610907733770656354, 0, 1247, 95, 1247, 1247, 1247, 95, 1247, 1247, 95, 95, 1247, 1247, 95, 95, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 95, 95, 1247, 1247, 95, 95, 1247, 1247, 4610208325081831050, 3882100650859541370, 4529773327354435922, 4610653497997951286, 4610270584617268578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_3_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.l suffix2285 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_3_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.r suffix2285 = some suffix2286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.r ([3727932219864389730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2286
  | decide +kernel

theorem ok_root_3_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.l suffix2286 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.l ([3300046043598602246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_3_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.r suffix2287 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.r ([4565918075656540166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.l suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.r suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.l suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.r suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.l suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.r suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.l suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.r suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.l suffix2288 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.r suffix2290 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.r ([3400126742672587770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.l suffix2291 = some suffix2305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.l ([0, 17, 4007882617434030998, 1950056104837474010, 2652617019851049130, 2364386756254871710, 3238084177943937846, 3030919817727895522, 2985787245693149190, 3620890854520283670, 17, 2211264187969107226, 2841767435922065130, 3157020010730522138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2305
  | decide +kernel

theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.r suffix2305 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.r ([0, 3998365244959680154, 3445249811548474002, 3998893009458043898, 3818529122701502090, 3944119739182475434, 3647912361371699658, 4332458826503805906, 4413523525941765322, 4566100272514660314, 3057940311987301242, 3381891064492107954, 3557038869177731522, 3674933298122688506, 3971871411686066602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.l suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.r suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.l suffix2320 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.l ([3629899092154966238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.r suffix2321 = some suffix2322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.r ([4287423993664251010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2322
  | decide +kernel

theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_9 T2_9 T3_3 T4_1 T5_8 suffix1929 = some suffix2322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_9 T3_3 T4_1 T5_8 suffix1930 = some suffix2322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix2322 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_9 ([0, 3317501332197219042, 4204744531519740138, 4078715265448154906, 3736989340519295530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix2327 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix2327 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1925 = some suffix2327 := by
  have h12 : allH [] run_root_3_1 suffix2327 = some suffix2327 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

theorem ok_root_3_2 : run_root_3 T4_2 suffix2327 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 2381363835126722566, 0, 0, 1, 3254151304375246854, 1, 0, 3834473593612337158, 4608924929853161822, 1, 4213408297419661318, 4609636562565038942, 4015329821203611654, 4609742768239411718, 1, 3493159413359894534, 0, 2714352632825180166, 3444141566093778950, 3511639111346192390, 3264595164855657238, 3819048409699737734, 0, 3925854652752642878, 3943596372319217218, 4069424483778715790, 4592822941479108614, 4502359385386206306, 3475762970198509074, 3998699496084194362, 3935182908613650146, 3164928666055090182, 3944349669930713094, 0, 4519617320696808538, 3434698410234546066, 4610898800458466230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([4176394273684414470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix2366 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix2366 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix2366 = some suffix2373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 0, 3502864309478793222, 3245863885804430370, 3002539243796070406, 3137888116172857350, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2373
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix2373 = some suffix2484 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0, 3047795374339866630, 1, 2624334516589559814, 0, 2660507693736706054, 0, 3084187934138580998, 2760017207321362438, 2894747264396288006, 2912884486203047942, 2696659541669199878, 2642756834646876166, 2876794258258419718, 0, 3138432804352835630, 2688214189131702278, 2571304707064463574, 2931074342875996166, 2949281619969892438, 2552878004143243270, 2436074139725799430, 13, 2885968141075210246, 2904245701089452038, 0, 2309640365295534086, 0, 2075699217813741574, 1715789059077980182, 17, 2318971839254036486, 2471273238381010950, 2228320424824078342, 2165147382824591366, 1570988711236247558, 0, 2462454837571149830, 1, 2786660881895907334, 2615498180206133254, 2552553149661356038, 1, 1, 1, 2471383000695185414, 2768611384922030086, 1, 0, 2372505818636443654, 2768778094195195910, 2759963902373871622, 2444624830731870214, 2300729162947665926, 2642545702393339910, 2597658874779901958, 2354421162926202886, 2183460024244895750, 3038897005543153670, 2750728584344797190, 2732907188982153222, 2642536940685180934, 2588651692738551814, 0, 2408438391056801798, 2255456612499767302, 17, 1, 2201290426136993798, 1814174698772709382, 2534512457336897542, 2462367074041708550, 2165261749318377478, 0, 2021462774308864006, 1670480795952431110, 1373270364688531462, 729580953467633798, 1958263051935113222, 1607228391459520518, 1364061009695260678, 657382862300389382, 2408569731316391942, 2219664434096267270, 17, 1409377699572154374, 2327390837771640838, 2120427264614195206, 1868208788970749958, 1382127712375521286, 3174144941272507110, 2562543986512642182, 2867572112546299910, 2912945792306642950, 0, 0, 2696641580124717062, 2633810551039582214, 2606481884210970630, 2525583804553535494, 2237319025537343494, 1922313033248530438, 0, 2354177547755120490, 594330023262054434, 1913356948517667582, 8801688851399678, 1850025077855881226, 2579375121217873194, 1017694776271770438, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2484
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix2484 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 0, 1724191070408556550, 8820998620955142, 558391819103698950, 0, 21, 8107569435076458, 7451418699566438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix2493 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix2493 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2494 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([3388831060287716494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1923 = some suffix2495 := by
  have h12 : allH [] run_root_3 suffix2495 = some suffix2495 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add v.v) T1_9 T2_9 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2495 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2495 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2496 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2499 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2501 = some suffix2502 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([4508672683036540934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2502
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2502 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 3913632653306288762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2504 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 0, 0, 3511505894857237350, 3691078133176010418, 3574697611412086790, 3664795408165134550, 3916187745834173714, 0, 13, 13, 13, 3407835142506046318, 13, 3591779039073675002, 3352973909613709410, 0, 0, 3690330464547957530, 13, 3942083442718833466, 3608852254908652498, 0, 3308792290455552006, 3462010880867868678, 4285333381739557494, 3200617989991424006, 4312135635566170118, 0, 3529573070126563558, 3281593615426339774, 3816765506396059018, 3492365595720152994, 3335786971760803846, 3389767967623450934, 4194760011865158398, 3708186534096729706, 0, 4607943741187897722, 0, 4382631363325344642, 3887384938235444334, 3697460633386139414, 4238041967876897418, 3985725687515315318, 0, 13, 3028134194152467590, 0, 3271566068659837234, 3179800827845500606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add T4_7.v).add v.v) T1_9 T2_9 T3_4 T4_7 v

theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix2555 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix2555 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix2555 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix2555 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix2555 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix2555 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_5 ([0, 0, 0, 2831534871721885702, 1, 3110274872750702598, 4079974844116004870, 3960365888831841198, 3217720508109801026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_6.l suffix2565 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_6.l ([0, 3575045005777035270, 3539006880114434398, 0, 2660841133950607366, 2913033745082630150, 515, 591, 3844517179922187802, 0, 515, 1359, 515, 1359, 3273040553371066374, 3390309442953396230, 0, 2822856538612269062, 1211, 1211, 2768769482819117062, 1211, 0, 2624742195720036358, 2624786055959658502, 17, 591, 2840914750125146118, 515, 2480794339670384646, 591, 1211, 1211, 1211, 591, 1211, 2786880333493157894, 1211, 591, 591, 3110980893446291462, 3156060664068702214, 591, 2786730941628940294, 2804780399981674502, 1211, 591, 3038888278194692102, 3083968065988575238, 1211, 591, 4583380618719019014, 0, 339, 339, 339, 515, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 515, 515, 515, 3745235678249743142, 3844587549212307758, 3754436391752184350, 339, 339, 339, 0, 4610949165979231162, 1359, 339, 1359, 0, 1359, 515, 1359, 1359, 339, 515, 1359, 515, 339, 515, 1211, 1211, 339, 339, 1359, 1359, 3826854625905754238, 3691623491681673646, 591, 515, 1359, 3709761258965958662, 3736756245096128646, 4296431433487311902, 591, 4456276652912432314, 4249058293528745410, 1359, 1359, 3700943029837299718, 3327241687820066822, 3997446053106189426, 4611181398674277654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_4_7_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l suffix2682 = some suffix2683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l ([3236962239640765438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2683
  | decide +kernel

theorem ok_root_4_7_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r suffix2683 = some suffix2684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2684
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_09
