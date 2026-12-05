import MUB6Joint.FirstArithmetic.Parts.Slab06_09.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix2713 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_9 ([0, 1541729160412536630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_2_11 : run_root_9_2 T5_11 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix2320 = some suffix2715 := by
  have h12 : allH [] run_root_9_2 suffix2715 = some suffix2715 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_3.v).add v.v) T1_6 T2_9 T3_9 T4_3 v

theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix2715 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix2715 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 0, 4322583196984706030, 3826750895067318122, 2443653185305939214, 2209562555547659686, 9, 2939523098252218262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_9_3_8_b0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.l suffix2740 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.l ([0, 9, 3001679934602068518, 9, 1687270957873464626, 9, 3434306973738860886, 9, 2381265105046766550, 9, 9, 9, 9, 9, 9, 9, 1920859110223673146, 9, 9, 9, 9, 9, 3861726604760219998, 9, 1711, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_9_3_8_b0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.r suffix2769 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.r ([0, 7041218611030450, 2380227167273575498, 638055391284828282, 7040377702751202, 620348855712405618, 1928723711958533690, 6257652756483102, 6186559378451774, 6908657831340954, 1711, 708120670815963786, 1711, 6459281244941718, 2272035222241305978, 13, 7595362351106914, 6890478454353134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_9_3_8_b0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.l suffix2787 = some suffix2812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.l ([0, 9, 8047146144336842, 9, 7887751942991326, 9, 135106902678391666, 9, 8380195603893846, 9, 9, 7628420313341534, 9, 7697999827292038, 9, 9, 9, 9, 773710758921936134, 9, 116228292770320382, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2812
  | decide +kernel

theorem ok_root_9_3_8_b0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.r suffix2812 = some suffix2829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.r ([0, 21, 7743372984159406, 21, 21, 7915094106541118, 6951165940502014, 21, 21, 21, 1439, 6942267480608342, 7504615576932150, 21, 7637441215352270, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2829
  | decide +kernel

theorem ok_root_9_3_8_b0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.l suffix2829 = some suffix2830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2830
  | decide +kernel

theorem ok_root_9_3_8_b0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.r suffix2830 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.r ([286642256165932406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_9_3_8_b0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.l suffix2831 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_9_3_8_b0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.r suffix2832 = some suffix2833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.r ([7637595343629910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2833
  | decide +kernel

theorem ok_root_9_3_8_b0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.l suffix2833 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.l ([0, 9, 3826401616304767118, 9, 3048259644797350518, 9, 9, 9, 9, 9, 4159931802901598214, 4403956845737353222, 3710842943981039870, 9, 3889865427417600206, 3273853042570875486, 9, 1711, 9, 1711, 9, 9, 9, 9, 9, 4610027495622254654, 9, 1711, 9, 9, 9, 3408529068798747706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_9_3_8_b0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.r suffix2865 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.r ([0, 2812906983018722182, 1497644786558121834, 1273603898489296714, 7541978526989306, 2614994889826120710, 1237724634733139802, 7832438214605682, 3227589992515859142, 1993357001156990722, 2021253560523560626, 899421405177715346, 2993569937467159398, 1894524237146756842, 1886330555650283170, 863590756198128178, 1711, 1711, 1711, 1711, 2812845409500005498, 1209238487883897114, 818977829073045986, 7330420594085182, 1703, 1703, 1711, 1719, 1731, 1732148625934440522, 1724878473157220450, 8003463619288510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_9_3_8_b0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.l suffix2897 = some suffix2917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.l ([0, 9, 1220474082581039498, 81062106070658734, 9, 1914028150707812450, 1805942154532091946, 9, 1439, 9, 395908535791603710, 9, 9, 9, 3237548838812501810, 1719, 792629588460031894, 9, 1941049240580663802, 792630279677038198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2917
  | decide +kernel

theorem ok_root_9_3_8_b0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.r suffix2917 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.r ([0, 8354735883697390, 7593582392114550, 8072367655087694, 21, 8513374468611158, 21, 8160594663574990, 486167159064501302, 8011336881823198, 8547167866953422, 7905208081178246, 441263516159056810, 8152357577964870, 8617905726651950, 21, 1439, 6805752837959210, 7873785254309846, 7407910713503526, 8222321178988110, 7470170349473326, 8010493820022558, 21, 1719, 1719, 179375329924141054, 7697967177150382, 135105808438230710, 7865883008401062, 8467641640898494, 7821421498961678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_9_3_8_b0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.l suffix2949 = some suffix2950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2950
  | decide +kernel

theorem ok_root_9_3_8_b0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.r suffix2950 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.r ([1098068712042937814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_9_3_8_b0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.l suffix2951 = some suffix2952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.l ([1508026600327793710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2952
  | decide +kernel

theorem ok_root_9_3_8_b0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.r suffix2952 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.r ([80359122605084670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_9_3_8_b0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.l suffix2953 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1711, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_9_3_8_b0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.r suffix2982 = some suffix3010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.l T5_8.l.r ([0, 2017664821754853634, 653029627554561326, 446848424176778854, 5557088737488702, 9, 6212945457299078, 2819578388392187818, 851188144168365454, 1711, 23760465782591486, 2379399894737721258, 4960864682421918, 556144629288271334, 6353297970048758, 2234091355183774434, 1306973573063114230, 1, 9, 9, 2711595940384340602, 1459172921119841806, 1622431962859830814, 707968272090578942, 9, 770131428812570622, 1280668899003596390, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3010
  | decide +kernel

theorem ok_root_9_3_8_b0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.l suffix3010 = some suffix3043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.l ([0, 9, 952671051265867310, 5, 439664803527049214, 9, 9, 9, 9, 9, 1389915747013975510, 9, 701172348328779774, 9, 9, 9, 9, 5, 5, 5, 5, 9, 5, 5, 5, 9, 1839756349731241414, 5, 5, 9, 9, 9, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3043
  | decide +kernel

theorem ok_root_9_3_8_b0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.r suffix3043 = some suffix3071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.l T4_3.l.r T5_8.l.r ([0, 33523483979145214, 6326205744344926, 61002143857881086, 6906815496494902, 21, 1711, 6545901928058870, 259397811503427582, 6923850468470766, 7276044997427198, 6862827313065774, 43489148143431678, 21, 5, 1, 5, 21, 5, 5, 898108298874183678, 1, 691417567934488574, 1, 646302835628638206, 1, 493514485524520958, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3071
  | decide +kernel

theorem ok_root_9_3_8_b0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.l suffix3071 = some suffix3072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3072
  | decide +kernel

theorem ok_root_9_3_8_b0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.r suffix3072 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.l T5_8.l.r ([898479859518361174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_9_3_8_b0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.l suffix3073 = some suffix3074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3074
  | decide +kernel

theorem ok_root_9_3_8_b0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.r suffix3074 = some suffix3075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.l T3_9.l.r T4_3.l.r T5_8.l.r ([160460425407696894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3075
  | decide +kernel

theorem ok_root_9_3_8_b0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.l suffix3075 = some suffix3107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.l ([0, 9, 1711, 9, 1711, 9, 9, 9, 9, 9, 4528477941971608302, 9, 1711, 9, 9, 9, 9, 9, 9, 9, 3136582507101477322, 9, 9, 9, 9, 4248831607717533154, 9, 3546735180741441890, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3107
  | decide +kernel

theorem ok_root_9_3_8_b0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.r suffix3107 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.l T5_8.l.r ([0, 1703, 1703, 1711, 1711, 1711, 627020691884944910, 1711, 1711, 1703, 1703, 1703, 1703, 1703, 1703, 1711, 1711, 3369235602867223074, 1738395848807931598, 2000988932673633950, 969480240825933822, 2955806491798870394, 1234336278585458686, 1722390797484899926, 672700396869726206, 1703, 1703, 1703, 1703, 1703, 1703, 1711, 1711] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_9_3_8_b0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.l suffix3140 = some suffix3173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.l ([0, 9, 1711, 9, 980725009355071486, 9, 9, 9, 9, 9, 1719, 9, 1354743466246893374, 9, 9, 9, 1044496666216755198, 9, 2173338891686247934, 9, 1462077791141420918, 9, 9, 9, 9, 9, 2506895312127876406, 9, 1786460109920181838, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3173
  | decide +kernel

theorem ok_root_9_3_8_b0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.r suffix3173 = some suffix3206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.l T4_3.l.r T5_8.l.r ([0, 1711, 1711, 457811032747372542, 151249955865186302, 304935583693377534, 7144121942814662, 250909615861583870, 7346105748729806, 1711, 1711, 665248993967943678, 313599234423099390, 1711, 1711, 449344818806788094, 124668188420902910, 1164119391872671742, 672972444946681854, 880779592270397438, 529252926496575486, 925833575074758654, 457107762043391998, 691883743441346558, 349329041094455294, 1443685204189421566, 1711, 1070159165918130174, 682568596037513214, 1209903029926584318, 1711, 881263342833709054, 502644736396783614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3206
  | decide +kernel

theorem ok_root_9_3_8_b0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.l suffix3206 = some suffix3207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3207
  | decide +kernel

theorem ok_root_9_3_8_b0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.r suffix3207 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.l T5_8.l.r ([0, 9, 691078238920608806, 9, 7145195038617254, 9, 9, 9, 9, 1371728713096313634, 9, 394746660591754562, 9, 9, 9, 8003182992543302, 9, 789201795585277950, 9, 366895761430859774, 9, 9, 9, 9, 9, 1397728575992025030, 9, 956772134911532950, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_9_3_8_b0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.l suffix3239 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_9_3_8_b0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.r suffix3240 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.l.r T3_9.l.r T4_3.l.r T5_8.l.r ([0, 9, 7364307467767550, 9, 21, 9, 296909311473569790, 7733580232642454, 233418627609800702, 7733185263603630, 9, 7865813392248518, 9, 21, 9, 223202288031469566, 9, 160380342759976958, 9, 9, 9, 21, 9, 421615552241807358, 692349918956580862, 313687272025665534, 9, 187692511763378174, 9, 124712193976938494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_9_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_3.l T5_8.l suffix2739 = some suffix3270 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_9.l T3_9.l T4_3.l T5_8.l suffix2740 = some suffix3270
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2953)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2833)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2829)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2787)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2769)
            · exact ok_root_9_3_8_b0_b0
            · exact ok_root_9_3_8_b0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2812)
            · exact ok_root_9_3_8_b0_b2
            · exact ok_root_9_3_8_b0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2830)
            · exact ok_root_9_3_8_b0_b4
            · exact ok_root_9_3_8_b0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2832)
            · exact ok_root_9_3_8_b0_b6
            · exact ok_root_9_3_8_b0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2949)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2865)
            · exact ok_root_9_3_8_b0_b8
            · exact ok_root_9_3_8_b0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2917)
            · exact ok_root_9_3_8_b0_b10
            · exact ok_root_9_3_8_b0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2950)
            · exact ok_root_9_3_8_b0_b12
            · exact ok_root_9_3_8_b0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2952)
            · exact ok_root_9_3_8_b0_b14
            · exact ok_root_9_3_8_b0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3075)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3071)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3010)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2982)
            · exact ok_root_9_3_8_b0_b16
            · exact ok_root_9_3_8_b0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3043)
            · exact ok_root_9_3_8_b0_b18
            · exact ok_root_9_3_8_b0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3072)
            · exact ok_root_9_3_8_b0_b20
            · exact ok_root_9_3_8_b0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3074)
            · exact ok_root_9_3_8_b0_b22
            · exact ok_root_9_3_8_b0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3206)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3140)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3107)
            · exact ok_root_9_3_8_b0_b24
            · exact ok_root_9_3_8_b0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3173)
            · exact ok_root_9_3_8_b0_b26
            · exact ok_root_9_3_8_b0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3207)
            · exact ok_root_9_3_8_b0_b28
            · exact ok_root_9_3_8_b0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3240)
            · exact ok_root_9_3_8_b0_b30
            · exact ok_root_9_3_8_b0_b31

theorem ok_root_9_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_3.l T5_8.r suffix3270 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_3.l T5_8.r ([0, 6204494985178782, 21, 0, 13, 7075042815507758, 979817931946859170, 25441302426426758, 13, 43667021656759526, 5905742432026150, 6617207779061366, 13, 6925268334857678, 303618229702499854, 6292036370603814, 6951356431269638, 6740087074135814, 340166253433855214, 7250715353947710, 6968982859841134, 16362754408525822, 115495838688100350, 7593306801598326, 428869357111070718, 114615052642201598, 123491057180020734, 21, 0, 230297661446328318, 60132096409997310, 1, 5729360352481142, 6484982480277318, 527974826876563454, 248931721021796350, 267622928652709886, 96389446157946878, 141206742306283518, 1, 6783912362995694, 1, 1, 1, 17, 1, 1, 1, 1, 17, 1, 1, 1, 1, 1, 1, 600467440540340222, 0, 6616271208517622, 21, 6932707126783966, 6871589616234310, 21, 159984760257171454, 15702609844842494, 106196436577447934, 21, 7108912454651846, 1, 7284593729966006, 1, 1, 1, 21, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 21, 339909169192259582, 0, 6283715673665118, 6793051626040958, 6644501633130254, 7074475171745534, 1, 7049353395936742, 7285795859131958, 1, 1, 1, 1, 1, 1, 1, 1, 313494604003307518, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_9_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_3.r T5_8.l suffix3374 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_3.r T5_8.l ([0, 8239113441566446, 7548939387973118, 369212453321863166, 8054199650340774, 8098643435163470, 539254322504556534, 34367719720603646, 170130393800581118, 21, 9, 7531200372461454, 1071017092904427518, 539051868016750590, 169985130879348734, 9, 350094656763523070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_9_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_3.r T5_8.r suffix3391 = some suffix3395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_3.r T5_8.r ([0, 21, 250443625641512958, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3395
  | decide +kernel

theorem ok_root_9_3_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_3.l T5_8.l suffix3395 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_3.l T5_8.l ([0, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_9_3_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_3.l T5_8.r suffix3400 = some suffix3403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_3.l T5_8.r ([0, 340543319436054526, 79562707252080638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3403
  | decide +kernel

theorem ok_root_9_3_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_3.r T5_8.l suffix3403 = some suffix3404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_3.r T5_8.l ([890307610637807614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3404
  | decide +kernel

theorem ok_root_9_3_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_3.r T5_8.r suffix3404 = some suffix3404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3404
  | decide +kernel

theorem ok_root_9_3_8_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.l suffix3405 = some suffix3427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.l ([0, 4457221544888901638, 4340295492966993926, 4566209337525825542, 3746642321660187182, 5, 3521524230531322502, 5, 5, 5, 4610176329333850318, 4610247029008023758, 4610901379540337126, 4611614155207324206, 9, 4610568567028387934, 9, 4071182745215906510, 4610449017397907790, 4611684052267963070, 4610700173868880094, 4224375119684006646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3427
  | decide +kernel

theorem ok_root_9_3_8_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.r suffix3427 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.r ([0, 5, 5, 2426550662117463690, 1471466192299366842, 5, 5, 2318561289850328690, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1703, 1703, 1719, 1719, 3845036139505275550, 2254802998767130562, 2454126477302568826, 1088884463913409434, 4025025145776116606, 5, 2922227133965146018, 1735, 5, 5, 2751161240528099130, 1651834099582638722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_9_3_8_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.l suffix3460 = some suffix3467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.l ([0, 2373395072541792170, 3746991823430510170, 2589566711587096970, 1355579482170756622, 2418430612656490746, 2877796899275725034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3467
  | decide +kernel

theorem ok_root_9_3_8_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.r suffix3467 = some suffix3494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.r ([0, 1292126499633109682, 512590253823892742, 171133919587098358, 8256880204209926, 1247143657606224450, 521676935508532334, 8327566582996598, 5, 5, 206696549961441022, 5, 1719, 1719, 413931628836007934, 98064371310161918, 990789523267288286, 8397866490142550, 162038346456948734, 8151060423049110, 1598774541667105982, 566869861704146758, 666511062296305662, 296495189160812542, 1553739270865370042, 620975205052849686, 89576244647526398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3494
  | decide +kernel

theorem ok_root_9_3_8_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.l suffix3494 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.l ([3435585722085193658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_9_3_8_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.r suffix3495 = some suffix3496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.r ([2192363300107328450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3496
  | decide +kernel

theorem ok_root_9_3_8_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.r T5_8.l.l suffix3496 = some suffix3496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3496
  | decide +kernel

theorem ok_root_9_3_8_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.r T5_8.l.r suffix3496 = some suffix3497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_3.l.r T5_8.l.r ([792323284720230398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3497
  | decide +kernel

theorem ok_root_9_3_8_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.l T5_8.l.l suffix3497 = some suffix3498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.l T5_8.l.l ([3782194631156963218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3498
  | decide +kernel

theorem ok_root_9_3_8_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.l T5_8.l.r suffix3498 = some suffix3499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.l T5_8.l.r ([2723378025423968898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3499
  | decide +kernel

theorem ok_root_9_3_8_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.r T5_8.l.l suffix3499 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.r T5_8.l.l ([2769710117803834398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_9_3_8_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.r T5_8.l.r suffix3500 = some suffix3501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_3.l.r T5_8.l.r ([1823224503358987766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3501
  | decide +kernel

theorem ok_root_9_3_8_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.l T5_8.l.l suffix3501 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.l T5_8.l.l ([3602218372407760914] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_9_3_8_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.l T5_8.l.r suffix3502 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.l T5_8.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_9_3_8_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.r T5_8.l.l suffix3503 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_9_3_8_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.r T5_8.l.r suffix3503 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_3.l.r T5_8.l.r ([1661245042464923142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_9_3_8_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.l suffix3504 = some suffix3529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.l ([0, 9, 4609841519352972030, 4385276302029612146, 4331465902318233106, 9, 4529111441057137334, 9, 3773099460685522458, 4610096305821893446, 4611093266221958610, 4610387066123412174, 4458314746337592634, 9, 4609427140632364402, 9, 4069565552592812330, 9, 9, 9, 9, 4609734703692940690, 4186993059976521978, 4610060674069259530, 4124299576430143570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3529
  | decide +kernel

theorem ok_root_9_3_8_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.r suffix3529 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.l T5_8.l.r ([0, 1703, 1703, 1703, 1703, 1703, 1703, 1731, 1731, 1703, 1703, 1735, 1735, 4588466192942897774, 1735, 1735, 1735, 1703, 1703, 1703, 1703, 1703, 1703, 1731, 1703, 1703, 1703, 1739, 1703, 1739, 1703, 4611039570171243674, 1703] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_9_3_8_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.l suffix3562 = some suffix3580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.l ([0, 3638253683913640066, 2778267976143981570, 1742105811148516854, 9, 2616499758971521906, 1454508753069436694, 2985442355770739450, 2012330585244118270, 2931839505492822690, 9, 2714219225155689510, 2020726455690677606, 2696754581621382358, 1867960309661994518, 2822419965878602618, 2867935348597074906, 2084150684351524142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3580
  | decide +kernel

theorem ok_root_9_3_8_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.r suffix3580 = some suffix3613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_3.l.r T5_8.l.r ([0, 1719, 1719, 872700106445434878, 484964469707599870, 1719, 1719, 665816367619788798, 296033462368456702, 1787273749638540902, 1719, 1210610687372111662, 665345674603606014, 1544730675311009494, 1719, 891312656417812478, 476419099687432190, 1813244213793058478, 1727, 1354052973921636142, 826894632781869054, 1516525607296126966, 1731, 1079667699390943230, 655969193491099646, 2074628914342571422, 1236757099944300542, 1615358509541797438, 980227843036311550, 1894955519796522622, 1061416107796910078, 1381492386045357838, 818300832685420542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3613
  | decide +kernel

theorem ok_root_9_3_8_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.l suffix3613 = some suffix3614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.l ([3101750975163828786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3614
  | decide +kernel

theorem ok_root_9_3_8_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.r suffix3614 = some suffix3647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_3.l.l T5_8.l.r ([0, 2701045928199002750, 1731, 2427183497552759226, 756173359477685830, 9, 1940057477240682770, 9, 8926927302041382, 4548116177418818414, 2606404404705762422, 2913826992439113970, 1739, 9, 2462579977829226570, 9, 1071661644066593990, 9, 1731, 2498311789518310406, 1731, 9, 9, 9, 683414337924100094, 4096905824043755330, 1739, 3021436843370392670, 1731, 9, 2561684813652819110, 9, 1071246938664595454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3647
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_09
