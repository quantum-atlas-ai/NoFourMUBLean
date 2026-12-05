import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_4.v).add v.v) T1_10 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 2804588137228017510, 0, 8197295293163602, 0, 801121761650628418, 1336715771014814002, 242542916990409698, 1061819482013441062, 8373594883545546, 611574469713992546, 693087812966160090, 1381557575467669778, 0, 1453171198073510926, 2400011337674529362, 1184442422627551706, 0, 0, 827976233715270818, 1372397216891401946, 1624018254070047810, 1625051795501978714, 8180115289753458, 494142513339840834, 7960299015152890, 745710773952005794, 369022489034535750, 935957046539327090, 1142555307370607358, 0, 2020123914642462962, 1407440851567082266, 1784670097136642242, 1696233748812536090, 1875489758227723850, 2759631028082449098, 2580479460025310202, 1661260921724397986, 8563828693108674, 0, 0, 3260613867308885874, 2976505526591978854, 3027724591635980294, 13, 3208273014578308930, 3055889791815999494, 3181937297321772146] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add v.v) T1_10 T2_4 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_1.v).add v.v) T1_10 T2_4 T3_1 T4_1 v

theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_3 : run_root_1_1 T5_3 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix50 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_7 ([0, 837300092335809182, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.l suffix55 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.l ([1184147631602120738] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_1_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_1_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.l suffix56 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.l ([0, 746559596877076642, 593551559074903586, 791494438098106266, 926976260965299218, 1151874766904104466, 854945055641982242, 1193005298672513582] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.r suffix64 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.r ([0, 998510487006312994, 1043388153647880498, 1353758295575788226, 1453224515269982282, 9, 1052795575663253274, 1426779062395196674] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.l suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.r suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.l suffix72 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.l ([2022037063865229590] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.r suffix73 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.r ([2552502392618468938] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.l suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.r suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.l suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.r suffix74 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.r ([2003503585677022442] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.l suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.r suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.l suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.r suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.l suffix75 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.l ([0, 8039343490948058, 8522784548551822] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_1_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.r suffix78 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.r ([0, 305052635361189158, 701052734236794470, 269503086978932678] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_1_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.l suffix82 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.l ([0, 89262750110619762, 332254819538655690, 161223587142383458, 404184870244849858, 17, 521722662767458562, 368653052624557418, 0, 421944182350248114, 819, 927, 927, 819, 927, 927, 59, 350295607174567434, 59, 819, 17, 629527579837552058, 819, 819, 927, 927, 819, 819, 927, 819, 819, 59, 927, 59, 819, 819, 59, 521722509129684866, 260777768529482834, 458672269007468082, 621479017232471258, 17, 702359230086517486, 8004082078333330, 7951511435098858, 7933782070622378, 7850450863249914, 8364515641694402, 0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 8259177324336986, 0, 819, 819, 927, 819, 819, 819, 819, 819, 819, 59, 819, 59, 819, 819, 819, 59, 819, 819, 927, 819, 819, 819, 819, 819, 819, 235, 819, 59, 819, 819, 819, 819, 152436024235006130, 8435202859120106, 8347456433698682, 207164988677240506, 180143443002643054, 0, 59, 59, 59, 59, 819, 59, 59, 59, 819, 59, 819, 59, 819, 819, 59, 59, 819, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_1_1_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix208 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l ([638222516908890954] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_1_1_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix209 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r ([998158642983378102] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_1_1_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix210 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l ([701105785958537802] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_1_1_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix211 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r ([1060997931584707530] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_1_1_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l ([944634416553466738] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_1_1_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix213 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r ([1461994219110989270] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_1_1_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix214 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l ([0, 745701977623190298, 9, 754665196412918490, 952515716434385942, 819, 9, 9, 59, 59, 59, 59, 819, 59, 59, 819, 819, 59, 59, 819, 819, 819, 9, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_1_1_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix245 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r ([0, 9, 59, 9, 9, 1069266258799492526, 9, 9, 59, 59, 59, 819, 59, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_1_1_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix259 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l ([827641742105778490] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_1_1_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix260 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_1_1_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix261 = some suffix262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l ([710539596252960818] ++ tail) = some tail from by
      intro tail
      rfl) suffix262
  | decide +kernel

theorem ok_root_1_1_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix262 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r ([1016392944405527066] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_1_1_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix263 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l ([990272765745436682] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_1_1_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix264 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r ([1399555007715482386] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_1_1_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix265 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_1_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix287 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_1_1_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l ([178881743355460742] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_1_1_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r ([583827477416197614] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_1_1_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l ([286774620391373682] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_1_1_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r ([682677970842074334] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_1_1_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix306 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_1_1_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r ([989107350600605694] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_1_1_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix336 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l ([0, 819, 819, 59, 59, 819, 819, 819, 819, 59, 59, 59, 59, 59, 59, 59, 59, 819, 819, 819, 819, 819, 819, 819, 819, 59, 59, 59, 59, 819, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_1_1_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix369 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r ([0, 934211046578347582, 9, 943165469300202998, 1190511604745084702, 819, 1307543621944438710, 9, 59, 1060276651822825022, 59, 59, 59, 819, 59, 59, 819, 1059977584354123662, 817073475902324270, 1068932007075979078, 819, 9, 819, 1640536928905834494, 59, 934175862323543686, 59, 59, 819, 819, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_1_1_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l ([503373669888694858] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_1_1_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r ([854298155762588610] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_1_1_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l ([278229216539990378] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_1_1_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r ([656087364967340874] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_1_1_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix405 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l ([0, 59, 59, 819, 819, 59, 59, 819, 819, 235, 819, 819, 819, 819, 819, 59, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_1_1_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix422 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r ([0, 819, 819, 59, 819, 819, 819, 819, 819, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_1_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix435 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_1_1_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix468 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_1_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.r suffix207 = some suffix501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.r suffix208 = some suffix501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix209)
            · exact ok_root_1_1_8_b19_b0
            · exact ok_root_1_1_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix211)
            · exact ok_root_1_1_8_b19_b2
            · exact ok_root_1_1_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix213)
            · exact ok_root_1_1_8_b19_b4
            · exact ok_root_1_1_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix245)
            · exact ok_root_1_1_8_b19_b6
            · exact ok_root_1_1_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
            · exact ok_root_1_1_8_b19_b8
            · exact ok_root_1_1_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix262)
            · exact ok_root_1_1_8_b19_b10
            · exact ok_root_1_1_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
            · exact ok_root_1_1_8_b19_b12
            · exact ok_root_1_1_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_1_1_8_b19_b14
            · exact ok_root_1_1_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_1_1_8_b19_b16
            · exact ok_root_1_1_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_1_1_8_b19_b18
            · exact ok_root_1_1_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
            · exact ok_root_1_1_8_b19_b20
            · exact ok_root_1_1_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_1_1_8_b19_b22
            · exact ok_root_1_1_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_1_1_8_b19_b24
            · exact ok_root_1_1_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_1_1_8_b19_b26
            · exact ok_root_1_1_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_1_1_8_b19_b28
            · exact ok_root_1_1_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_1_1_8_b19_b30
            · exact ok_root_1_1_8_b19_b31

theorem ok_root_1_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.l suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_1_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.r suffix502 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.r ([2480724491145841658] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_1_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.l suffix503 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.l ([0, 1580762606293321458, 1175438976326582502, 1436648242918507358, 3980413804033380790, 2093829338374438918, 17, 1152919503988386314, 1261005367377667438, 0, 819, 819, 819, 819, 819, 927, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 3556739801005995930, 3435723154242613622, 3935094946146301090, 17, 17, 0, 59, 819, 59, 819, 819, 819, 819, 59, 3755074108026736846] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.r suffix556 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.r ([0, 2291068665318845026, 0, 9, 9, 819, 819, 819, 819, 819, 59, 819, 9, 9, 0, 819, 59, 59, 59, 819, 819, 59, 59, 0, 59, 59, 59, 59, 0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 2569499541009124694, 0, 819, 819, 819, 819, 819, 819, 819, 819, 59, 59, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 59, 819, 819, 819, 819, 0, 819, 59, 819, 819, 819, 819, 819, 59, 819, 819, 819, 3754304859893217834, 2746559907089872646, 9, 0, 819, 819, 819, 819, 819, 0, 819, 819, 819, 819, 0, 59, 59, 59, 59, 819, 819, 819, 59, 59, 59, 59, 59, 59, 59, 819, 59, 59, 59, 819, 819, 819, 59, 59, 59, 59, 59, 819, 59, 59, 0, 59, 819, 59, 59, 819, 59, 819, 59, 59, 59, 59, 59, 59, 59, 819, 59, 59, 819, 819, 59, 59, 59, 59, 59, 59, 819, 819, 59, 59, 0, 819, 819, 819, 819, 819, 819, 819, 819, 4555725279090956138] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_1_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.l suffix723 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_1_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.r suffix723 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_1_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.l suffix724 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.l ([0, 287922297111581890, 864690251464446286] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.r suffix727 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.r ([0, 917977635085096482, 5, 1116787015589827182, 3850321041020687650, 5, 5, 620739956716869410, 953579640960588066, 972565424019347026, 3125495651677419654, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 1166431409292882358, 1373095674446353714] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_1_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.l suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_1_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.r suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_1_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.l suffix787 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_1_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.r suffix789 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.r ([0, 2381997918746206214, 2841770215389163750, 2841768231148013378, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 819, 59, 59, 59, 59, 59, 59, 3827105313944842390, 4087887480965256150, 2562545751419830454] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_1_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_8.v) T1_10 T2_4 T3_1 T4_1 T5_8 suffix54 = some suffix826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_4 T3_1 T4_1 T5_8 suffix55 = some suffix826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_1_1_8_b0
            · exact ok_root_1_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_1_8_b2
            · exact ok_root_1_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
            · exact ok_root_1_1_8_b4
            · exact ok_root_1_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_1_8_b6
            · exact ok_root_1_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_1_8_b8
            · exact ok_root_1_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_1_8_b10
            · exact ok_root_1_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_1_8_b12
            · exact ok_root_1_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_1_8_b14
            · exact ok_root_1_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix82)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_1_1_8_b16
            · exact ok_root_1_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix207)
            · exact ok_root_1_1_8_b18
            · exact ok_root_1_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_1_1_8_b20
            · exact ok_root_1_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
            · exact ok_root_1_1_8_b22
            · exact ok_root_1_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_1_1_8_b24
            · exact ok_root_1_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
            · exact ok_root_1_1_8_b26
            · exact ok_root_1_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
            · exact ok_root_1_1_8_b28
            · exact ok_root_1_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_1_1_8_b30
            · exact ok_root_1_1_8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
