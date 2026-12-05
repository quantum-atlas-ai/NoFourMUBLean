import MUB6Joint.FirstArithmetic.Parts.Slab11_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_6.v).add v.v) T1_11 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 374606148933324798, 0, 1, 2396538008467193854, 0, 1, 2666347998004178942, 1, 1, 3297493982679240702, 3465775066272194558, 0, 0, 0, 0, 0, 0, 0, 2179749283201027574, 1801446992096415326] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix21 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2729187286907735294, 2612094296960667038, 0, 0, 17, 0, 0, 3324103639692941706, 0, 17, 3968337936544905410] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix32 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4120799544612035218, 0, 3634544399834068922, 0, 9, 3679447210718845378, 3761889338346198858] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix39 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4166830305395734826, 4607259591199132050, 3017418889504496154, 3958670593191532826, 17, 0, 4355172326497294522, 3994699768175614234, 3325304297799747674] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix48 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3996032444014479674, 1903083229787716294, 0, 0, 0, 5, 2440956833590556826, 2117769353670073234, 2756208677978192330, 0, 2395921506719357106, 1919180544650771702, 2963375264597244306, 3251606429982742938, 5, 0, 0, 17, 3450389490810459658, 3940657019063859218, 3627018766727092194, 4229590781296515234] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add v.v) T1_11 T2_6 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix70 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add v.v) T1_11 T2_6 T3_5 T4_5 v

theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix72 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.l suffix74 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.l ([1766800844620323346] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_5_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.r suffix75 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.r ([645149450985011954] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_5_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.l suffix76 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.l ([2404962187161269874] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_5_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.r suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.r ([1819723951148889722] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_5_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.l suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_5_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.r suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_5_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.l suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_5_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.r suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.r ([996801903490757246] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.l suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.r suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.l suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.r suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.l suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.r suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.l suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.r suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.l suffix79 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.l ([2172538227211864666] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_5_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.r suffix80 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.r ([0, 5, 5, 5, 5, 1658811209433619710, 13, 1015333024905419886, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_5_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.l suffix89 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.l ([0, 2072799328971240946, 13, 3449964374519706534] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_5_5_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.r suffix93 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.r ([0, 5, 5, 2801245104302274050, 17, 1613349187900929738, 1122404657205868490, 2495264230245135102, 2116892016414553114, 5, 5, 5, 5, 2639667940571470530, 2414391966063131482, 3224583133789427658, 3071461338610620530, 0, 5, 5, 5, 13, 1069991947168200546, 1956708999348876182, 1641263691842188402, 5, 13, 5, 13, 13, 3009715381137832370, 13, 2452095654919288370, 2235676582192592762, 13, 13, 0, 5, 5, 2144849130365646818, 1856306797736884554, 502450433323669666, 6887606235126290, 1226686484686304674, 735495380271101738, 5, 5, 5, 5, 5, 5, 5, 5, 2055646945476189262, 1767179074603327054, 2901255387804072834, 2720671924182056342, 1344553194138024698, 862527296495975630, 159, 159, 13, 5, 5, 5, 13, 5, 2227171249212094026, 2010849173884106570, 0, 17, 2622512626231406710, 2442021504783741158, 17, 5, 3904899286822811386, 3243868134225998550, 3252387438022095806, 3994699967225221334, 5, 3001342407154332398, 3635699962785804294, 0, 17, 17, 2171348534106780086, 1792492518386955014, 17, 17, 5, 5, 17, 17, 5, 5, 2892659299521843206, 2820316158802808838, 17, 17, 17, 159, 159, 17, 17, 3464562583393007058, 3441802993081513658, 17, 17, 2929082760507159454, 195, 3698420864648212566, 3707041465063436550, 5, 5, 13, 5, 3126915375741006582, 2883660071173092294] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_5_5_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.l suffix211 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.l ([1983756478836206066] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_5_5_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.r suffix212 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.r ([0, 6905756917316026, 1173469185681820242, 214255241719380986, 7494906279627386, 890067864159549786] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_5_5_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.l suffix218 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.l ([0, 2172872479132931682, 3081791076721651814] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_5_5_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.r suffix221 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.r ([0, 879997043278296122, 87311354813216178, 2045806142339878918, 1342968073270849622, 5, 1947510007964463110, 0, 13, 304916572936091050, 9, 763712693524705742, 9, 9, 13, 5, 13, 1079377378455853106, 1759121855286621150, 2559654281803502814, 13, 359298418062022314, 9, 755233182541067094, 13, 1813446731291947902, 13, 1106948887064604942, 0, 7512275396630274, 7292896771545146, 340181201052218222, 6704138871616834, 7706347855443474, 7504393954740026, 9, 7205842624316570, 5, 5, 5, 5, 8176363173147590, 7912952568509754, 350186636362903574, 7777030116315510, 556942229629057418, 7406481334057754, 159, 159, 7894828225349618, 7627071088707850, 376764066031363314, 7275764725237418, 1106627674190337834, 629272501985064986, 1507131768241648706, 167, 431523137339405770, 8149794161268418, 611561887464681918, 26050196035072718, 0, 9, 1785292186489139206, 9, 9, 2047063561934163974, 2532976787663384582, 3428040495332373106, 3018874181194502150, 3018527130757632006, 9, 1578689339203772422, 9, 9, 2452413396717400142, 2911253819397926918, 1921375974179958790, 1, 0, 1343631912265560070, 861412921651376438, 2307007189365981190, 2063386667337498630, 9, 628122899566027166, 9, 9, 1794756627312439302, 1443326571984113670, 2388801482254462982, 2235512226879680518, 1416832654127755270, 1033965319451217926, 1, 1830636827114962950, 159, 159, 2999959145478463494, 2828268811401666878, 1209192246267289950, 167, 2190344590700453894, 1883686988421431302, 2245089737536696526, 167, 2866024592503623686, 2784669897458118662, 1615087408158052358, 1164657325944401926, 2317086850087362566, 2136793614937694214, 1079219642467878138, 7389826222212738, 2173076692135362566, 1317314208184524806, 2002210681746355354, 1416725618715784490, 2812411237772234758, 2443002268472037382, 413359729511756294, 1993346354280255494] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_5_5_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_5_5_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.r suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_5_5_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_5_5_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.r suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.r ([2712715636173174074] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_5_5_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.l suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_5_5_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.r suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_5_5_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.l suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_5_5_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.r ([2407597191225823238] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_5_5_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_2.v) T1_11 T2_6 T3_5 T4_5 T5_2 suffix73 = some suffix345 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_5 T4_5 T5_2 suffix74 = some suffix345
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix75)
            · exact ok_root_5_5_2_b0
            · exact ok_root_5_5_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_5_5_2_b2
            · exact ok_root_5_5_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
            · exact ok_root_5_5_2_b4
            · exact ok_root_5_5_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
            · exact ok_root_5_5_2_b6
            · exact ok_root_5_5_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b8
            · exact ok_root_5_5_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b10
            · exact ok_root_5_5_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b12
            · exact ok_root_5_5_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b14
            · exact ok_root_5_5_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix80)
            · exact ok_root_5_5_2_b16
            · exact ok_root_5_5_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_5_5_2_b18
            · exact ok_root_5_5_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
            · exact ok_root_5_5_2_b20
            · exact ok_root_5_5_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
            · exact ok_root_5_5_2_b22
            · exact ok_root_5_5_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_5_5_2_b24
            · exact ok_root_5_5_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_5_5_2_b26
            · exact ok_root_5_5_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_5_5_2_b28
            · exact ok_root_5_5_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_5_5_2_b30
            · exact ok_root_5_5_2_b31

theorem ok_root_5_5_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.l suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.l ([6079229015489266] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_5_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.r suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_5_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.l ([1225443155696940722] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_5_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.r suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_5_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.l suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_5_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.r suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_5_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.l suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.l ([6327391794230126] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_5_5_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.r suffix349 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_5_5_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.l suffix349 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_5_5_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.r suffix349 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_5_5_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.r suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.l suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.r suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.l suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.r suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_5_5_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.l suffix350 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.l ([0, 5, 5, 1172194060044074638, 6403666000838318, 6448646714842606, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_5_5_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.r suffix357 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_5_5_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.l suffix357 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.l ([0, 5, 17, 617984473350273226, 122589020843669970, 1720540545484322122, 1315225769898669698, 5, 5, 5, 5, 2189168729491766234, 1972987786432609342, 17, 17, 0, 5, 5, 5, 5, 6712293987039970, 5, 203767545520453874, 5504020869044826, 5, 5, 5, 5, 5, 5, 5, 1442665055043534846, 1262433684459995134, 2441026959715598246, 2134800326945628158, 150747449080422222, 6448169923182526, 187, 509343772899565566, 5, 5, 5, 5, 5, 5, 1758480760865552474, 1488089174719330674, 626895163549023350, 0, 17, 1477188119827199346, 1215979573124446034, 17, 5, 5, 17, 5, 5, 2711834347186360326, 17, 17, 17, 187, 2143720820469287674, 17, 17, 3360483439240279994, 5, 17, 17, 195, 1684700610181462254, 3634579714326131214, 3377707714548167622, 1963576989507819714, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2433230829602731370] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_5_5_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.r suffix462 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.r ([0, 1603307036248897986, 2226048057890305578] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_5_5_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.l suffix465 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.l ([0, 7011361149205534, 7450547082615402] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_5_5_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.r suffix468 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_5_5_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.l suffix468 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.l ([0, 6343987878754170, 689920236845003358, 5, 1488072889285472430, 1069212096169767422, 0, 7117356928104730, 6546212537931538, 6432129314449490, 7021382066710058, 5, 21, 5, 5, 21, 7522303885210494, 21, 7160791747783626, 6985303464987694, 167, 187, 7416346873235930, 7029877478230082, 6854230193613146, 79815849715693882, 7521293557316106, 167, 276428117466151210, 7864436290574306, 21, 7680143799178498, 7407876938479258, 6405671515028154, 0, 356697922990289654, 5232704458257682, 1684442854147899398, 1396124637081641558, 249644866704392958, 6301124875863194, 1095627602949251078, 726099611917640030, 1051328978498875574, 681849383062335990, 2028118254856572934, 1721574786711728134, 493454448622358534, 6925217691193574, 1569296356532555782, 1208832765230952454, 171, 187, 2495002584732206090, 2206772285654894114, 171, 6010931115124466, 1477928182473474350, 1162500449654088614, 195, 187, 2649162167348686854, 2396354331956572166, 87211471175414002, 6863498835055110, 1866375688008720390, 1469760313278664710, 0, 5303098527479554, 339408943170188118, 1288847064884408326, 21, 717720860113547270, 229691662936058682, 1945563541425817514, 5940622072686730, 914732101102585274, 834514518636754434, 501090091213518722, 2008640615926935958, 1675418223748363270, 6652615529501842, 21, 843338388348424198, 428791941475766774, 7135524639393882, 6591597842923902, 6530058540615082, 880718840781076058, 376254745125320570, 0, 5, 5, 5, 5, 5, 5, 1, 1605641563310256134, 5, 5, 5, 5, 5, 2668138990250283014, 2532837796419203078, 1318069854728613910, 1007198592718336278, 2110114832361828358, 1884820742243586054, 5, 5, 5, 5, 5, 5, 1, 5, 0, 5, 5, 5, 1308316233132167174, 5, 5, 5, 2316506933571350806, 2091195208208216630, 700813329542672958, 421449638353040246, 1578444318169550854, 1159433970148954118, 5, 5, 5, 5, 5, 5, 5, 7724450283476146, 21, 1326805302770061318, 268460060085047302] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_5_5_3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.r suffix611 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.r ([0, 5259511551817922, 21, 1141252419045291178, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_5_5_3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.l suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_5_5_3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.r suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_5_5_3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.l suffix617 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.l ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_5_5_3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.r suffix621 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.r ([2460859812137645306] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_5_5_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.l suffix622 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_5_5_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.r suffix622 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_5_5_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.l suffix622 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.l ([0, 5, 5, 5, 5, 1, 1444118914861404166] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_5_5_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.r suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.r ([710085848753762862] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_5_5_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_3.v) T1_11 T2_6 T3_5 T4_5 T5_3 suffix345 = some suffix630 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_5 T4_5 T5_3 suffix346 = some suffix630
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
            · exact ok_root_5_5_3_b0
            · exact ok_root_5_5_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_5_5_3_b2
            · exact ok_root_5_5_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_5_5_3_b4
            · exact ok_root_5_5_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
            · exact ok_root_5_5_3_b6
            · exact ok_root_5_5_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
            · exact ok_root_5_5_3_b8
            · exact ok_root_5_5_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b10
            · exact ok_root_5_5_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b12
            · exact ok_root_5_5_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b14
            · exact ok_root_5_5_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix616)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
            · exact ok_root_5_5_3_b16
            · exact ok_root_5_5_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
            · exact ok_root_5_5_3_b18
            · exact ok_root_5_5_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_5_5_3_b20
            · exact ok_root_5_5_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix611)
            · exact ok_root_5_5_3_b22
            · exact ok_root_5_5_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
            · exact ok_root_5_5_3_b24
            · exact ok_root_5_5_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix621)
            · exact ok_root_5_5_3_b26
            · exact ok_root_5_5_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
            · exact ok_root_5_5_3_b28
            · exact ok_root_5_5_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix629)
            · exact ok_root_5_5_3_b30
            · exact ok_root_5_5_3_b31


end MUB6Joint.Seed0Native.Slab11_06
