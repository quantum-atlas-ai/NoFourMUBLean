import MUB6Joint.FirstArithmetic.Parts.Slab05_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_4.v).add v.v) T1_5 T2_4 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_4.v).add T3_0.v).add v.v) T1_5 T2_4 T3_0 v L5

noncomputable def run_root_0_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_0.v).add T4_0.v).add v.v) T1_5 T2_4 T3_0 T4_0 v

theorem ok_root_0_0_0 : run_root_0_0 T5_0 suffix0 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_0 ([0, 2909814979391649266, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_1 : run_root_0_0 T5_1 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_2 : run_root_0_0 T5_2 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_3 : run_root_0_0 T5_3 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_4 : run_root_0_0 T5_4 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_5 : run_root_0_0 T5_5 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_6 : run_root_0_0 T5_6 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_7 : run_root_0_0 T5_7 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_8 : run_root_0_0 T5_8 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_9 : run_root_0_0 T5_9 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_10 : run_root_0_0 T5_10 suffix4 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_10 ([0, 1552346327527669766, 844911965681418246, 107108437770367190, 1642171779239637118] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_0.l T5_11.l suffix10 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_0.l T5_11.l ([0, 1649833176975012486, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_0.l T5_11.r suffix14 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_0.l T5_11.r ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_0.r T5_11.l suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_0.r T5_11.r suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_0.l T5_11.l suffix18 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_0.l T5_11.l ([0, 1479708487342968838, 0, 2036835599251009542, 5, 5, 2388529717435559942, 2802160790533042638, 1847433675063144454, 2342432972143063686, 5, 1, 3207440913869566062, 13, 2837846617602650422, 1433432336954732550, 5, 5, 5, 1866243969105178630, 5, 1271078300051042358, 5, 5, 5, 1, 5, 1, 5, 943173236382347270, 1622477225175544342, 1957441715428990982, 0, 2758291002114519046, 3207735325027725638, 2199140953094557702, 2639828765336662558, 3128087449715859462, 3734990560746795126, 1055, 1055, 1, 3518417926136754182, 1, 3099204869232259270, 1, 1, 1, 3405616692133359670, 2308115555593613318, 1079, 1649807150076940294, 2288802797757395718, 1187, 1187, 1187, 1187, 1, 3243860836170592462, 1, 2820175008922333550, 1, 3608916159610482742, 1, 3099582783312359678, 1506448400423383046, 0, 1612903344173387782, 2207157728990720766, 1261261706168889758, 1882669831963014086, 1973622189512560646, 2477496705797321366, 1441493626432516286, 2071891247575856006, 1, 2729636961202467254, 1, 2972945604247810374, 1, 2621427279024091710, 1171814132920348910, 1910183804538975126, 968852902405730910, 5, 1424275102198878214, 2144511524981437270, 1131105522624229830, 1819970920140239870, 1, 5, 5, 1, 2702940535370281422, 1, 2396458240754840214, 2586704907264217094, 1, 1, 1, 2640492836184444934, 709882934328291390, 0, 5, 5, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 5, 5, 5, 5, 21, 1307726267650405174, 1354196456121577478, 0, 1578795972475949062, 5, 1023991124915646774, 5, 2191980094790635526, 1187, 1353219875643846686, 1187, 1, 5, 5, 5, 1, 3262323354178154918, 1, 5, 5, 5, 5, 5, 1372636356496323222, 5, 826500393860068118, 5, 5, 5, 5, 5, 2587742562059956230, 5, 5, 5, 907706740776865798, 0, 5, 5, 21, 987689365968777662, 5, 816143493385679598, 5, 5, 5, 5, 1, 5, 5, 5, 21, 5, 5, 21, 5, 5, 5, 5, 5, 5, 1, 2226662995642020158, 5, 1, 2524085117161304158, 1, 2298500490297602190] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_0_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_0.l T5_11.r suffix214 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_0.l T5_11.r ([0, 2388115025391776758, 5, 2090389353317528618, 0, 3243486418143540234, 5, 2855842676501115986, 5, 3563444078253175790, 3509189441602188706, 3117200790742103090, 3180110130192577962, 3491149513857430150, 5, 3162096487630893798, 5, 3770548474941010510, 3680291412353479714, 3396415480632701622, 5, 5, 5, 5, 5, 3270907722643535050, 5, 2847204466434766034, 5, 5, 5, 5, 5, 3527516582366409470, 5, 5, 5, 3027339526369441154, 0, 2513305291160810666, 17, 17, 2729574641218614426, 5, 2405078051198072074, 17, 5, 3062876446914507574, 5, 17, 5, 5, 5, 2495624749040792834, 5, 5, 5, 5, 5, 5, 5, 5, 5, 17, 5, 2775433604237357462, 3054797320995467534, 5, 2856177143061147990, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2100051234495919070, 5, 5, 5, 5, 2721873729851224622, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_0_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_0.r T5_11.l suffix329 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_0.r T5_11.l ([0, 951819603241545734, 1613008042784190902, 1361487774015812270, 2091000656247648566] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_0_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_0.r T5_11.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_0.r T5_11.r ([1211475823424759654] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_0.l T5_11.l suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_0.l T5_11.r suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_0.r T5_11.l suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_0.r T5_11.r suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_0.l T5_11.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_0.l T5_11.l ([2578172344920682502] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_0_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_0.l T5_11.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_0.l T5_11.r ([2632065964060676102] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_0_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_0.r T5_11.l suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_0_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_0.r T5_11.r suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_0_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_0.l T5_11.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_0.l T5_11.l ([1141752735893288250] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_0_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_0.l T5_11.r suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_0.l T5_11.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_0.r T5_11.l suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_0.r T5_11.r suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_0.l T5_11.l suffix339 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_0.l T5_11.l ([0, 21, 5, 818364316204921350, 1650781969425888290, 21, 1362173490727220166, 5, 5, 5, 1759168260651085958, 2172979967279755926, 5, 5, 5, 21, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_0_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.r T4_0.l T5_11.r suffix359 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.r T4_0.l T5_11.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_0_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_0.r T5_11.l suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_0.r T5_11.l ([1173128134237614998] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_0_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.r T4_0.r T5_11.r suffix382 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.r T4_0.r T5_11.r ([63633045072115866] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_0_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.l T4_0.l T5_11.l suffix383 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.l T4_0.l T5_11.l ([1677373322582553826] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_0_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.l T4_0.l T5_11.r suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.l T4_0.l T5_11.r ([1686354210825696458] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_0_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.l T4_0.r T5_11.l suffix385 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_0_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.l T4_0.r T5_11.r suffix385 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_0_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.r T4_0.l T5_11.l suffix385 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.r T4_0.l T5_11.l ([0, 1, 5, 1, 5, 1, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.r T4_0.l T5_11.r suffix403 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.r T4_0.l T5_11.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_0_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.r T4_0.r T5_11.l suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_4.r T3_0.r T4_0.r T5_11.l ([1983503508229321326] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_0_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.r T4_0.r T5_11.r suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_4.r T3_0.r T4_0.r T5_11.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_0_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_0.v).add T4_0.v).add T5_11.v) T1_5 T2_4 T3_0 T4_0 T5_11 suffix9 = some suffix425 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_4 T3_0 T4_0 T5_11 suffix10 = some suffix425
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
            · exact ok_root_0_0_11_b0
            · exact ok_root_0_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_0_0_11_b2
            · exact ok_root_0_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix329)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_0_0_11_b4
            · exact ok_root_0_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_0_0_11_b6
            · exact ok_root_0_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_0_11_b8
            · exact ok_root_0_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_0_11_b10
            · exact ok_root_0_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_0_0_11_b12
            · exact ok_root_0_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
            · exact ok_root_0_0_11_b14
            · exact ok_root_0_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix383)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_0_0_11_b16
            · exact ok_root_0_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
            · exact ok_root_0_0_11_b18
            · exact ok_root_0_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix359)
            · exact ok_root_0_0_11_b20
            · exact ok_root_0_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix382)
            · exact ok_root_0_0_11_b22
            · exact ok_root_0_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix384)
            · exact ok_root_0_0_11_b24
            · exact ok_root_0_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
            · exact ok_root_0_0_11_b26
            · exact ok_root_0_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix423)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
            · exact ok_root_0_0_11_b28
            · exact ok_root_0_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix424)
            · exact ok_root_0_0_11_b30
            · exact ok_root_0_0_11_b31

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix425 := by
  have h12 : allH [] run_root_0_0 suffix425 = some suffix425 := rfl
  have h11 := prepend (f := run_root_0_0) ok_root_0_0_11 h12
  have h10 := prepend (f := run_root_0_0) ok_root_0_0_10 h11
  have h9 := prepend (f := run_root_0_0) ok_root_0_0_9 h10
  have h8 := prepend (f := run_root_0_0) ok_root_0_0_8 h9
  have h7 := prepend (f := run_root_0_0) ok_root_0_0_7 h8
  have h6 := prepend (f := run_root_0_0) ok_root_0_0_6 h7
  have h5 := prepend (f := run_root_0_0) ok_root_0_0_5 h6
  have h4 := prepend (f := run_root_0_0) ok_root_0_0_4 h5
  have h3 := prepend (f := run_root_0_0) ok_root_0_0_3 h4
  have h2 := prepend (f := run_root_0_0) ok_root_0_0_2 h3
  have h1 := prepend (f := run_root_0_0) ok_root_0_0_1 h2
  have h0 := prepend (f := run_root_0_0) ok_root_0_0_0 h1
  exact h0

theorem ok_root_0_1 : run_root_0 T4_1 suffix425 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([6793782476211466, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix427 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix427 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 3762027417560636806, 0, 9, 0, 2398767220830844666, 2525043743338263730, 9, 2894128124755177878, 0, 2534041631044516178, 9, 9, 2597003815789329034, 0, 2804001942168934874, 3028988705843648746, 3316840244589885834, 2911938404507499338, 0, 9, 9, 9, 3200538796385675994, 9, 2821981761896036922, 9, 9, 9, 0, 3253949076944312354, 3555232275455015114, 9, 3573940826444053442, 3118822873166871298, 3460638309418531842, 3735771749593324474, 3298685671047609098, 3689926349553597518] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

noncomputable def run_root_0_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_0.v).add T4_11.v).add v.v) T1_5 T2_4 T3_0 T4_11 v

theorem ok_root_0_11_0 : run_root_0_11 T5_0 suffix466 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_0 ([0, 2479339209828071066, 5, 2668138275478173834, 2389240030397724922, 5, 2218288228673255514, 2847763007465643038, 5, 2371217685686958122] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_1 : run_root_0_11 T5_1 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_2 : run_root_0_11 T5_2 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_3 : run_root_0_11 T5_3 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_4 : run_root_0_11 T5_4 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_5 : run_root_0_11 T5_5 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_6 : run_root_0_11 T5_6 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_7 : run_root_0_11 T5_7 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_8 : run_root_0_11 T5_8 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_9 : run_root_0_11 T5_9 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_11_10 : run_root_0_11 T5_10 suffix476 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_10 ([0, 1921606060871677098, 1327104746237981062, 1922059327262371846, 1588277901046364226, 665048937635247546, 1237538073324024662, 2074455709188126938, 1353827267389683122, 2119746775140004710] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_0_11_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_11.l T5_11.l suffix487 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_11.l T5_11.l ([0, 9, 9, 1975887519828406286, 2353406242065478390, 9, 9, 9, 9, 9, 9, 9, 2398802327893644954, 1345563526722220886, 1957229868714292538, 9, 9, 9, 9, 9, 2038770617146142886, 2389355788473725702, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_0_11_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_11.l T5_11.r suffix512 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_11.l T5_11.r ([0, 9, 5, 2596142804358919346, 5, 9, 9, 5, 9, 2875234306526015958, 9, 2659641223723087706, 5, 5, 5, 9, 2632619668883265474, 5, 2929664022502438210, 5, 2605105971768325226, 5, 9, 9, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_0_11_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_11.r T5_11.l suffix537 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.l T4_11.r T5_11.l ([0, 1506994130041876486, 2001729707841680006, 1677074736858788526, 1948857117674590214, 2371359025083183846, 1479884537381720070, 1992572923726000718, 2496976228045533190, 9, 2541862570680111110, 836168612539527846, 1560570166322918530, 5, 1327540280856933006, 1966193018968995042, 809085365200613838, 1587503700371305478, 1668991547615473766, 2082785593447674478, 5, 2119676862098567262, 2416315702135747254, 1794951385289035782, 2154755089376473598] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_0_11_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_11.r T5_11.r suffix562 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.l T4_11.r T5_11.r ([0, 5, 5, 5, 2623067567865984242, 5, 5, 5, 2667725710939910550, 2902167848925262382, 2712620849633948102, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_0_11_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_11.l T5_11.l suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_11.l T5_11.l ([2371763249612289866] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_0_11_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_11.l T5_11.r suffix588 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_11.l T5_11.r ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_0_11_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_11.r T5_11.l suffix591 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_0.r T4_11.r T5_11.l ([0, 9, 9, 1939691434977529862, 2389223813200998846, 9, 9, 2417517064872509446, 0, 9, 9, 3335429052695371782, 3906391374815031446, 9, 9, 1, 4510383700130533382, 9, 9, 1, 9, 9, 1, 9, 9, 9, 3038507934665486342, 3442748865130787406, 9, 9, 3530029033807626246, 4060243090147897774, 9, 9, 1, 3762232180772696150, 1, 9, 1, 1, 9, 1, 1, 1, 1, 1994301431782806454, 2398916582630749506, 1174470653617631318, 1957088917228352430, 9, 9, 1832444516321751046, 0, 9, 9, 2552721311784390662, 2983574744906855498, 9, 9, 3156775029554868494, 3501972091521987602, 9, 9, 1, 3424646557381685742, 9, 9, 1, 3861864950540530046, 2688109804532983394, 3236593530713397114, 1697423483014738790, 5, 9, 2481480474203362378, 3011211128291194506, 9, 9, 2849329751967903750, 5, 9, 3408378379881893894, 3465706032062264246, 9, 9, 1, 2461237220833489310, 9, 1, 2794776100117410046] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_0_11_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_11.r T5_11.r suffix681 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_0.r T4_11.r T5_11.r ([0, 9, 5, 2685897888998880354, 5, 9, 3118524549990183986, 3271162722837853802, 9, 2965024601182040518, 5, 9, 2659614741181232882, 5, 5, 5, 9, 2704465719721981258, 5, 9, 5, 5, 5, 9, 2938477485341274902, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_0_11_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_11.l T5_11.l suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_11.l T5_11.l ([2380498053879559038] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_0_11_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_11.l T5_11.r suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_11.l T5_11.r ([2470561250719822270] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_0_11_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_11.r T5_11.l suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.l T4_11.r T5_11.l ([2281163699089568054] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_0_11_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_11.r T5_11.r suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.l T4_11.r T5_11.r ([2335224547118149638] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_0_11_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_11.l T5_11.l suffix711 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_0_11_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_11.l T5_11.r suffix711 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_0_11_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_11.r T5_11.l suffix711 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_0.r T4_11.r T5_11.l ([2542513094672773214] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_0_11_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_11.r T5_11.r suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_0.r T4_11.r T5_11.r ([2542495528231366766] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_0_11_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_11.l T5_11.l suffix713 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_11.l T5_11.l ([0, 1768795513935919138, 2110641908169324698, 782674664982836882, 1579015074431891314, 9, 1813783105928337338, 2146626767672875114, 9, 2443706253922981754, 1471431022246540490, 2011132215043290650, 9, 9, 9, 1768482170302601834, 1263824303959308578, 1813703829421750618, 2164517806131599834, 962550180186347570, 1659903816922822826, 9, 9, 2236496338411641122] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_0_11_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_11.l T5_11.r suffix737 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_11.l T5_11.r ([0, 2416516757423388986, 5, 5, 5, 9, 2416534461161142586, 5, 2713525926410319914, 5, 5, 5, 9, 2668525234700662802, 5, 2173383499459852962, 5, 5, 2479382223799712378, 5, 5, 5, 2749747893810813602, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_0_11_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_11.r T5_11.l suffix762 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.l T4_11.r T5_11.l ([0, 304840201224582546, 5, 917650592501855666, 1642021446010009306, 439833695176619178, 5, 1052138869652190166, 5, 5, 1642374088259269614, 2083136964038489450, 1281672685503378182, 5, 1389845928847865946, 21, 5, 1273052101022316266, 5, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_0_11_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_11.r T5_11.r suffix783 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.r T2_4.l T3_0.l T4_11.r T5_11.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_0_11_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_11.l T5_11.l suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_0.r T4_11.l T5_11.l ([2281559040791763090] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_04
