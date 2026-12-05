import MUB6Joint.FirstArithmetic.Parts.Slab01_02.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix2330 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_10 ([3960715684266111414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix2331 = some suffix2332 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_11 ([4175981451751191722] ++ tail) = some tail from by
      intro tail
      rfl) suffix2332
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix546 = some suffix2332 := by
  have h12 : allH [] run_root_10_7 suffix2332 = some suffix2332 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

noncomputable def run_root_10_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_2.v).add T3_10.v).add T4_8.v).add v.v) T1_1 T2_2 T3_10 T4_8 v

theorem ok_root_10_8_0 : run_root_10_8 T5_0 suffix2332 = some suffix2333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_0 ([3404726393336453610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2333
  | decide +kernel

theorem ok_root_10_8_1 : run_root_10_8 T5_1 suffix2333 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_1 ([0, 1667243574468540706, 2342782714928692106, 2314856069836265354, 2801244129235687898, 5, 3270647563857950522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_10_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_8.l T5_2.l suffix2341 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_8.l T5_2.l ([213553781894281370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_10_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_8.l T5_2.r suffix2342 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_8.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_10_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_8.r T5_2.l suffix2342 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_10_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_8.r T5_2.r suffix2342 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_10_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_8.l T5_2.l suffix2342 = some suffix2352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_8.l T5_2.l ([0, 1523687229115857698, 6978016672406490, 2055128696070447102, 1088008459824074606, 9, 5, 1308869663001671642, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2352
  | decide +kernel

theorem ok_root_10_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_8.l T5_2.r suffix2352 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_8.l T5_2.r ([0, 21, 278148790834343630, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_10_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_8.r T5_2.l suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_10_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_8.r T5_2.r suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_10_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_8.l T5_2.l suffix2356 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_8.l T5_2.l ([0, 1775216561225725354, 753625982362973158, 2386914643219010406, 1612920962007683078, 5, 5, 2631085131204391374, 2181469030898741254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_10_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_8.l T5_2.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_8.l T5_2.r ([6688370834862566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_10_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_8.r T5_2.l suffix2366 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_10_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_8.r T5_2.r suffix2366 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_10_8_2_b12_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.l suffix2367 = some suffix2387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.l ([0, 5, 5, 3017706975279447018, 2153667560455797554, 1982460775054179170, 2225110391321523442, 17, 2828266478308555042, 17, 5, 5, 5, 5, 5, 5, 5, 3423119006154881106, 2847230673930942170, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2387
  | decide +kernel

theorem ok_root_10_8_2_b12_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.r suffix2387 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.r ([0, 628079371562775930, 21, 406145075148487766, 7427463960451274, 798828750551644842, 7181250464151874, 1149481251174871710, 114705449063346518, 1122380471041258586, 111, 111, 1450456705866397834, 6056072904758978, 5, 449008745591075622, 1533697689357645650, 458217957944718858, 5, 511970959645734610, 1668208197824934486, 817741180530847862, 5, 826554831169647110, 371, 111, 1920066342229112354, 952593824264221810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_10_8_2_b12_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.l suffix2415 = some suffix2416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.l ([2161945466017675682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2416
  | decide +kernel

theorem ok_root_10_8_2_b12_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.r suffix2416 = some suffix2417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.r ([1095244304051337546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2417
  | decide +kernel

theorem ok_root_10_8_2_b12_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.l suffix2417 = some suffix2441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.l ([0, 3414155133976002254, 2811060223752011774, 2576662366108000254, 1, 1, 1, 17, 3377704829453376854, 17, 17, 3661747792694956030, 17, 3360771645080673390, 2847885049641040998, 5, 3190237391029108478, 9, 3805889137114528610, 3571886862979038002, 3234099856867851066, 3734271347643170022, 3671370486038781374, 3706941885835206358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2441
  | decide +kernel

theorem ok_root_10_8_2_b12_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.r suffix2441 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.r ([0, 111, 52612473209556894, 1397639541488631806, 214346390228078214, 2370838526945390590, 1542898342434746366, 2208524497033129982, 1353580289722560510, 111, 111, 2242798972411657854, 702570227173649878, 379, 111, 2801965978809126910, 379, 1948027969557494762, 1043632419635624562, 1803693308627647418, 1034326367966583394, 2542440881973362582, 1705493769076059622, 9, 9, 371, 111, 2433168062883559994, 1018670362004552546, 379, 367, 3180504986127392766, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_10_8_2_b12_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.l suffix2474 = some suffix2475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.l ([2684151366284057886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2475
  | decide +kernel

theorem ok_root_10_8_2_b12_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.r suffix2475 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.r ([1639994864977977038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_10_8_2_b12_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.l suffix2476 = some suffix2477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.l ([2810252526844663442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2477
  | decide +kernel

theorem ok_root_10_8_2_b12_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.r suffix2477 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.r ([0, 1891519865772814342, 1104705530606219270, 371, 111, 17, 1076676968901120990, 17, 1856370961573142534, 17, 2260815405161595230, 17, 2144859855184130054, 1551203251904794630, 2009641975036244358, 1316796392068198406, 371, 371, 2477540866063856622, 1496535696519721310, 2567841978913271814, 2055184077932253190, 3206569844492620070, 2405923872218034182, 17, 2234373927494733830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_10_8_2_b12_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.l suffix2503 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_10_8_2_b12_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.r suffix2503 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.r ([2071663407139542618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_10_8_2_b12_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.l suffix2504 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.l ([3233590316022995426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_10_8_2_b12_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.r suffix2505 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.r ([0, 371, 111, 17, 371, 3589374437710573126, 371, 17, 379, 17, 2828268094610712226, 17, 17, 3332670453759990570, 17, 371, 371, 3179547412016224274, 371, 4255906189779258710, 367, 3751503675381693670, 379, 3625403862261491122, 371, 17, 371, 4030727111267633594, 371, 17, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_10_8_2_b12_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.l suffix2536 = some suffix2537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2537
  | decide +kernel

theorem ok_root_10_8_2_b12_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.r suffix2537 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.r ([0, 17, 2359893301967965910, 17, 1838135949666547498, 17, 2657130455039122934, 2314857200993803774, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_10_8_2_b12_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.l suffix2547 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.l ([2595543837770249802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_10_8_2_b12_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.r suffix2548 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.l.r ([0, 5, 5, 1228271397730514162, 5, 5, 5, 2262999182782493770, 1597109265418416838, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_10_8_2_b12_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.l suffix2564 = some suffix2565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2565
  | decide +kernel

theorem ok_root_10_8_2_b12_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.r suffix2565 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_10_8_2_b12_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.l suffix2566 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.l ([3108900606480218498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_10_8_2_b12_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.r suffix2567 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.l.r ([0, 2218525473967700194, 1525600816230905842, 5, 9, 9, 9, 9, 9, 2713288029035820866, 383, 2533003641317488570, 1822139343146317426, 3388747643747302346, 367, 3064321971798932338, 2272472255793093162, 5, 5, 9, 9, 9, 5, 2209765123973706962, 5, 5, 3163981491235453170, 2606204305752971234, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_10_8_2_b12_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.l suffix2597 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.l ([2919446648088164850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_10_8_2_b12_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.r suffix2598 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.l.r ([2361779623902927234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_10_8_2_b12_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.l suffix2599 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.l ([3090231832273220606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_10_8_2_b12_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.r suffix2600 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.l T5_2.l.r ([0, 2289590382754787382, 1821770639082172422, 5, 5, 2712717108734587430, 2037855253839212550, 2550490936689816406, 1929610601592517014, 2604472989994520582, 1, 5, 2082451738106310662, 3189381934488612870, 2496685846312669190, 3000107750563770686, 2379363729155035142, 5, 5, 5, 2245319517053907110, 5, 5, 5, 1, 3099965018473492502, 2569138954913312774, 5, 2487924756670484486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_10_8_2_b12_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.l suffix2629 = some suffix2630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.l ([2909762760734668218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2630
  | decide +kernel

theorem ok_root_10_8_2_b12_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.r suffix2630 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_8.l.r T5_2.l.r ([2478033669982254006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_10_8_2_b12_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.l suffix2631 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.l ([3697961831655012130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_10_8_2_b12_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.r suffix2632 = some suffix2665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.l T5_2.l.r ([0, 371, 371, 3045631138702816762, 383, 4085807204781529546, 367, 3770370993621563898, 379, 4120922390693671478, 371, 3661625992130065358, 371, 4607292625995028354, 371, 4228885167642105842, 371, 3154429686860215378, 2632619730216678070, 5, 2479348015307944862, 3717273163394971498, 3182066817044575690, 3442439700608972722, 2920664932523439698, 3644653552493654590, 3136389656447275014, 3396894292126462798, 2911095523186307438, 4409969733193954650, 3933323453519622902, 3986596724729705994, 3500864007974155282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2665
  | decide +kernel

theorem ok_root_10_8_2_b12_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.l suffix2665 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.l ([3386923868802250810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_10_8_2_b12_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.r suffix2666 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.r T3_10.r.r T4_8.l.r T5_2.l.r ([0, 2829366255109011170, 2181512760783795538, 3405527153880595010, 2712716935270758650, 9, 17, 2721034450132529926, 17, 17, 3490568679383365282, 3107780577869166554, 5, 5, 5, 9, 5, 5, 2730828538608349886, 3689297954402727626, 3208024788115125538, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_10_8_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.r T4_8.l T5_2.l suffix2366 = some suffix2688 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.l T2_2.r T3_10.r T4_8.l T5_2.l suffix2367 = some suffix2688
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2547)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2476)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2417)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2387)
            · exact ok_root_10_8_2_b12_b0
            · exact ok_root_10_8_2_b12_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2416)
            · exact ok_root_10_8_2_b12_b2
            · exact ok_root_10_8_2_b12_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2441)
            · exact ok_root_10_8_2_b12_b4
            · exact ok_root_10_8_2_b12_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2475)
            · exact ok_root_10_8_2_b12_b6
            · exact ok_root_10_8_2_b12_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2504)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2503)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2477)
            · exact ok_root_10_8_2_b12_b8
            · exact ok_root_10_8_2_b12_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2503)
            · exact ok_root_10_8_2_b12_b10
            · exact ok_root_10_8_2_b12_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2536)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2505)
            · exact ok_root_10_8_2_b12_b12
            · exact ok_root_10_8_2_b12_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2537)
            · exact ok_root_10_8_2_b12_b14
            · exact ok_root_10_8_2_b12_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2599)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2566)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2548)
            · exact ok_root_10_8_2_b12_b16
            · exact ok_root_10_8_2_b12_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2565)
            · exact ok_root_10_8_2_b12_b18
            · exact ok_root_10_8_2_b12_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2597)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2567)
            · exact ok_root_10_8_2_b12_b20
            · exact ok_root_10_8_2_b12_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
            · exact ok_root_10_8_2_b12_b22
            · exact ok_root_10_8_2_b12_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2631)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2629)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_10_8_2_b12_b24
            · exact ok_root_10_8_2_b12_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2630)
            · exact ok_root_10_8_2_b12_b26
            · exact ok_root_10_8_2_b12_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2665)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2632)
            · exact ok_root_10_8_2_b12_b28
            · exact ok_root_10_8_2_b12_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2666)
            · exact ok_root_10_8_2_b12_b30
            · exact ok_root_10_8_2_b12_b31

theorem ok_root_10_8_2_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.l suffix2689 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.l ([0, 21, 21, 7375504447653282, 21, 7137966718289498, 8293999030130090, 169874337694355462, 7977907183374886, 8189030846653286, 7700812826071878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_10_8_2_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.r suffix2700 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_10_8_2_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.l suffix2700 = some suffix2701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.l ([6565945111075034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2701
  | decide +kernel

theorem ok_root_10_8_2_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.r suffix2701 = some suffix2701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2701
  | decide +kernel

theorem ok_root_10_8_2_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.l suffix2701 = some suffix2733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.l ([0, 8021277371411450, 21, 7779453365373914, 557415854159171582, 8408391287225966, 341089389190483966, 8179752847633894, 111, 7885617485777218, 7129118623632066, 7665680566045010, 111, 8101061239930438, 111, 7806391860141478, 224642324484770170, 8593109024123058, 332376914770622850, 21, 971984075850296526, 251945483123969070, 9, 9, 111, 8444039768778386, 7885375329933162, 8180156768765666, 111, 8866079704509338, 111, 35491896048446258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2733
  | decide +kernel

theorem ok_root_10_8_2_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.r suffix2733 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.r ([8197792037129246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_10_8_2_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.l suffix2734 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.l ([655268879591279998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_10_8_2_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.r suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.r ([7674570011847838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_10_8_2_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.r.l suffix2736 = some suffix2752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.r.l ([0, 13, 781176621806650238, 13, 13, 1487494096181035422, 13, 1069907825011060742, 880783380993601542, 503052955808194854, 637378092099678350, 13, 1641407375144181766, 1740266853741731846, 1191479013645000710, 1532863999491686406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2752
  | decide +kernel

theorem ok_root_10_8_2_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.r.r suffix2752 = some suffix2753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.l T5_2.r.r ([574793890882544406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2753
  | decide +kernel

theorem ok_root_10_8_2_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.r.l suffix2753 = some suffix2754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.r.l ([969153526908695714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2754
  | decide +kernel

theorem ok_root_10_8_2_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.r.r suffix2754 = some suffix2754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_8.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2754
  | decide +kernel

theorem ok_root_10_8_2_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.r.l suffix2754 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.r.l ([0, 111, 610690746530322226, 111, 13, 111, 925898464968055682, 111, 637457257118260146, 1856257102323676410, 1263009005824644418, 1666894811255694778, 13, 2513711368364890738, 1686214999833319706, 2278829785868499754, 1388661194407287130, 111, 557228092462892022, 111, 475925804357084290, 111, 111, 111, 111, 371, 1281498392875909566, 371, 1164193695988294246, 371, 387, 371, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_10_8_2_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.r.r suffix2787 = some suffix2804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.l T5_2.r.r ([0, 13, 494080932534295146, 13, 13, 1173473402829150338, 13, 377352388246873258, 13, 413601087305349122, 278572263463999442, 359320396997412842, 13, 13, 1070409752217482706, 13, 980135449220744674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2804
  | decide +kernel

theorem ok_root_10_8_2_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.r.l suffix2804 = some suffix2823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.r.l ([0, 13, 896937602791428014, 13, 13, 2053649709428517698, 13, 627931087308846434, 13, 1680308850012335018, 457735483143866682, 996689238839032878, 13, 1550012326041752246, 13, 379, 387, 1945563394315577666, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2823
  | decide +kernel

theorem ok_root_10_8_2_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.r.r suffix2823 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_8.l.r T5_2.r.r ([1168279480324540330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_10_8_2_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.l suffix2824 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.l ([872470281258529414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_10_8_2_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.r suffix2825 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_10_8_2_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.l suffix2825 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_10_8_2_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.r suffix2825 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_8.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_10_8_2_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.l suffix2825 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.l ([0, 936087383436646202, 342035067858745026, 9, 9, 9, 9, 9, 900111706573665314, 108085957323248526, 944743151287850258, 224766079673070682, 367, 873380440007370794, 1561537709539023098, 918047051914004522, 9, 9, 1579881978969191310, 873450894652224126, 9, 9, 1967155812543051506, 1409105978719467090, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_10_8_2_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.r suffix2851 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.l T5_2.r.r ([882238642551367610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_10_8_2_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.l suffix2852 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.l ([1723078481877809378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_10_8_2_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.r suffix2853 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_8.l.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_02
