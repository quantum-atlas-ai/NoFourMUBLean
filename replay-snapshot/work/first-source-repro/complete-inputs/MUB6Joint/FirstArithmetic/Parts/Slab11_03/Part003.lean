import MUB6Joint.FirstArithmetic.Parts.Slab11_03.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_6_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_1.r T4_6.r T5_5.r suffix2175 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_1_6_5_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix2176 = some suffix2200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.l ([0, 7470128200408390, 7611303561198894, 13, 7311789831417206, 7356233808870814, 13, 7083014409661758, 6933927437626606, 13, 13, 6889491664399742, 6617285038370174, 13, 13, 8099529446416062, 7804911568174926, 7329253415607830, 7364935823089302, 5, 13, 7118147057487462, 6986746454466382, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2200
  | decide +kernel

theorem ok_root_1_6_5_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix2200 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.r ([0, 2587, 2587, 13, 13, 259832186776526246, 3110038754511374018, 13, 13, 2607, 2587, 13, 13, 2615, 2587, 13, 13, 1516823747078659018, 3538619401945904906, 13, 13, 1381645946932174318, 3371475750280832978, 13, 13, 2723, 2723, 13, 13, 2723, 2615, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_1_6_5_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix2233 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_1_6_5_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix2234 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_1_6_5_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix2235 = some suffix2236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.l ([23573527178628790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2236
  | decide +kernel

theorem ok_root_1_6_5_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix2236 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.r ([0, 13, 13, 13, 13, 1085948049112902774, 3590450457390900730, 13, 13, 13, 13, 13, 13, 13, 9, 13, 13, 2072935604296551854, 3708110949025343266, 13, 13, 9, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_1_6_5_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix2260 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_1_6_5_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix2261 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_1_6_5_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix2262 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.l ([0, 17, 5860770266631334, 6705109145971782, 6178250071026282, 17, 17, 17, 5738402185505618, 17, 17, 17, 17, 17, 17, 17, 17, 6783784256220718, 6230154499071638, 6951382545128758, 6556662391593998, 17, 5676043253329822, 6669873066372526, 5976128481934646, 17, 17, 17, 815555302426716602, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_1_6_5_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix2295 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.r ([0, 2607, 2607, 1910616956241232946, 3734609988382007342, 2607, 2607, 1973139584990676314, 2045742536074540522, 2495001575256057402, 3904628605525856878, 2684153726123893470, 3941001085911326726, 17, 3760513301217579998, 17, 4030730039077212374, 2607, 2607, 2723, 4176283808764215590, 2615, 2615, 2568054539824907906, 4283996365394166318, 2607, 2607, 3197564383997723414, 4481503589900460038, 17, 4300945341889549338, 3125506359943447802, 4607226155629404398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_1_6_5_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.l ([1865000417986946994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_1_6_5_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix2329 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.r ([3297312224159974310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_1_6_5_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix2330 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.l ([1648325519200111378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_1_6_5_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix2331 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.r ([0, 2116699570605963562, 3940657856465269922, 13, 13, 17, 3877607384104367506, 13, 13, 17, 17, 17, 3913636259510350438, 17, 17, 17, 17, 2702167744705210994, 4391404812339557762, 13, 13, 17, 4121303003518072426, 13, 13, 17, 17, 17, 4445061186822689422, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_1_6_5_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix2364 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.l ([1900633390283679890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_1_6_5_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.r ([3224990746878821586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_1_6_5_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix2366 = some suffix2367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.l ([1875488898889555358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2367
  | decide +kernel

theorem ok_root_1_6_5_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix2367 = some suffix2386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.l T5_5.l.r ([0, 2192433737470319522, 3700849688334374930, 5, 9, 2426124106391886794, 4231592841644594858, 13, 13, 2695988797480500734, 3942966443738990450, 13, 13, 2939784795774786458, 4213877128045598658, 4448346638343337378, 3254830344100306110, 3979311629523585058, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2386
  | decide +kernel

theorem ok_root_1_6_5_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix2386 = some suffix2386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2386
  | decide +kernel

theorem ok_root_1_6_5_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix2386 = some suffix2387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.l T4_6.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2387
  | decide +kernel

theorem ok_root_1_6_5_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix2387 = some suffix2388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.l ([1874645331938303902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2388
  | decide +kernel

theorem ok_root_1_6_5_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix2388 = some suffix2389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.l T5_5.l.r ([3644726878232103322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2389
  | decide +kernel

theorem ok_root_1_6_5_b8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix2389 = some suffix2389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2389
  | decide +kernel

theorem ok_root_1_6_5_b8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix2389 = some suffix2390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_1.l.r T4_6.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2390
  | decide +kernel

theorem ok_root_1_6_5_b8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix2390 = some suffix2418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.l ([0, 7135524830306150, 412204893936590846, 5, 961864783861128206, 6836448918540262, 681901944524988414, 7004115943587590, 646120550690725454, 17, 653635486129156094, 6397186221309582, 969029765405154298, 17, 17, 17, 1224987181098958078, 1263974406388981590, 1389626663503380478, 1678016176849952038, 421167331361406974, 1451929064951996414, 5, 1920524462294309810, 17, 1703558983384756222, 456853767955283966, 2009677645096164934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2418
  | decide +kernel

theorem ok_root_1_6_5_b8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix2418 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.l T5_5.l.r ([0, 2723, 2723, 3064624777135208106, 4609095479497785950, 3751911738473303470, 2723, 3244188219470534570, 4608743549467026302, 2723, 2723, 3851017483990557686, 4608175876027204022, 4057751860409871194, 2723, 3895622273559602530, 4607903128084669126, 3664121168882834378, 4609437354138371714, 3380447809466537986, 4609596409905017930, 3906682392517778558, 4456015890862597930, 3988020943099271378, 4609270911170069778, 2735, 2723, 4608462195951646042, 4608769302787105646, 4607462511289928418, 4608355263133861418, 4607921055251695250, 4608505385326699578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_1_6_5_b8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix2451 = some suffix2452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.l ([3063010695005124882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2452
  | decide +kernel

theorem ok_root_1_6_5_b8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix2452 = some suffix2453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.l T4_6.l.r T5_5.l.r ([4247589337225528546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2453
  | decide +kernel

theorem ok_root_1_6_5_b8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix2453 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.l ([2720182178336500822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_1_6_5_b8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix2454 = some suffix2455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.l T5_5.l.r ([4228888455945447514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2455
  | decide +kernel

theorem ok_root_1_6_5_b8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix2455 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.l ([3062579685743344018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_1_6_5_b8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix2456 = some suffix2457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_1.l.r T4_6.l.r T5_5.l.r ([4103201469742319090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2457
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.l T4_6.l T5_5.l suffix2175 = some suffix2457 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.l T2_3.r T3_1.l T4_6.l T5_5.l suffix2176 = some suffix2457
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2366)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2262)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2233)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2200)
            · exact ok_root_1_6_5_b8_b0
            · exact ok_root_1_6_5_b8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2234)
            · exact ok_root_1_6_5_b8_b2
            · exact ok_root_1_6_5_b8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2260)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2236)
            · exact ok_root_1_6_5_b8_b4
            · exact ok_root_1_6_5_b8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2261)
            · exact ok_root_1_6_5_b8_b6
            · exact ok_root_1_6_5_b8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2330)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2328)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2295)
            · exact ok_root_1_6_5_b8_b8
            · exact ok_root_1_6_5_b8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
            · exact ok_root_1_6_5_b8_b10
            · exact ok_root_1_6_5_b8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2331)
            · exact ok_root_1_6_5_b8_b12
            · exact ok_root_1_6_5_b8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2365)
            · exact ok_root_1_6_5_b8_b14
            · exact ok_root_1_6_5_b8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2390)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2387)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2367)
            · exact ok_root_1_6_5_b8_b16
            · exact ok_root_1_6_5_b8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2386)
            · exact ok_root_1_6_5_b8_b18
            · exact ok_root_1_6_5_b8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2389)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2388)
            · exact ok_root_1_6_5_b8_b20
            · exact ok_root_1_6_5_b8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2389)
            · exact ok_root_1_6_5_b8_b22
            · exact ok_root_1_6_5_b8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2453)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2451)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2418)
            · exact ok_root_1_6_5_b8_b24
            · exact ok_root_1_6_5_b8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2452)
            · exact ok_root_1_6_5_b8_b26
            · exact ok_root_1_6_5_b8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2455)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2454)
            · exact ok_root_1_6_5_b8_b28
            · exact ok_root_1_6_5_b8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2456)
            · exact ok_root_1_6_5_b8_b30
            · exact ok_root_1_6_5_b8_b31

theorem ok_root_1_6_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.l T4_6.l T5_5.r suffix2457 = some suffix2579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.l T4_6.l T5_5.r ([0, 0, 4132425946611082046, 4348475291365130918, 13, 13, 3870953062094939306, 13, 13, 4608971947179893054, 4609138695015506270, 13, 13, 4401612704061194966, 4527933129665200742, 13, 13, 4105562360693433562, 9, 13, 13, 9, 13, 4609314702590214942, 4609332054308692662, 13, 13, 4311883449903621242, 9, 13, 13, 4104612966763479734, 13, 13, 3608777289000961450, 9, 13, 13, 0, 4608201989005631694, 4608601979158872310, 4221336907564892166, 4383677368207179782, 4607990882429424078, 4608461250000568766, 4491227618278621190, 4608646371798163478, 4607577252118638742, 4608122476494409902, 4238810097598103558, 4347226187256070150, 4607401321387446662, 4607999322375811446, 4481661566943571974, 4563165975669637126, 4608601996262900350, 4608830552855364150, 4608804882087051374, 4608980503182549150, 4608399703001514830, 4608698628388414182, 4608602520106221934, 4608839739672912238, 4607990500755915270, 4608364257206968782, 4608184517434908710, 4608505377064648774, 4607814587217162966, 4608245518314758782, 4608008552360771862, 4608382205766189326, 4608070682871136422, 3950598052240326974, 4122091002157006854, 4229020783695758310, 4436793227859698262, 3860323749163623070, 4121884370869551414, 4293711185575478842, 9, 13, 3843227888557999930, 13, 0, 4608988830889067478, 4609085510544368454, 4609130096825836046, 4609182658552005086, 4608786554832716922, 4608953603274056670, 4608927760639967966, 4609050716921971342, 4608399355645862726, 21, 4608531773924884886, 4608733946466197870, 4608236653443302382, 4608522491997733734, 4608364622136222302, 4608610792364392990, 4609340502651585778, 21, 4609437745173586798, 21, 4564119822566294914, 4609244222277387274, 9, 4608812608599123026, 21, 4608892233156928206, 21, 4608636729453675746, 21, 4608725098564920182, 21, 4608435239535354758, 4608158730202825398, 4608470973939802478, 4607736181850260946, 4338122547576464610, 4499834895721350126, 4545222735355527862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2579
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.l T4_6.r T5_5.l suffix2579 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.l T4_6.r T5_5.l ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_1_6_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.l T4_6.r T5_5.r suffix2586 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.l T4_6.r T5_5.r ([3815622004721787766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.r T4_6.l T5_5.l suffix2587 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.r T4_6.l T5_5.l ([0, 2712046580808526122, 13, 17, 3170542509548660674, 13, 13, 2900326162903411578, 4075766059664607410, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_1_6_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.r T4_6.l T5_5.r suffix2598 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.r T4_6.l T5_5.r ([4148316629864146498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_1_6_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.r T4_6.r T5_5.l suffix2599 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_1.r T4_6.r T5_5.l ([3450293873423206002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_1_6_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.r T4_6.r T5_5.r suffix2600 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_1.r T4_6.r T5_5.r ([4013595669831894050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.l T4_6.l T5_5.l suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.l T4_6.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.l T4_6.l T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.l T4_6.r T5_5.l suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.l T4_6.r T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.r T4_6.l T5_5.l suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.r T4_6.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.r T4_6.l T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.r T4_6.r T5_5.l suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_1.r T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.r T4_6.r T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_6_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.l T4_6.l T5_5.l suffix2601 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.l T4_6.l T5_5.l ([0, 4609147585545165322, 3914717307556863206, 0, 3853790927357221770, 4609885697041565570, 4609974298164745642, 4366374657764902882, 4591652018926470706, 4609375137669036778, 4609208209353877154, 4528434585289103170, 4609270404984628418, 4608829899691764538, 4608944403587745554, 4608997983605430250, 4609015309420594522, 4610122539027684114, 21, 21, 21, 21, 4608452806952236722, 4391017699166699054, 4607999506571151650, 4472435066756151938, 4608096779350755122, 4608979459755661602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_1_6_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.l T4_6.l T5_5.r suffix2629 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.l T4_6.l T5_5.r ([0, 4608636944360564426, 21, 4608619906510152994, 21, 4590341383887243090, 4608365008296527290, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_1_6_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.l T4_6.r T5_5.l suffix2637 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.l T4_6.r T5_5.l ([4608219745131730874] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_1_6_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.l T4_6.r T5_5.r suffix2638 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.l T4_6.r T5_5.r ([4608158429571118762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_1_6_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.r T4_6.l T5_5.l suffix2639 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.r T4_6.l T5_5.l ([4607797291088537986] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_1_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.r T4_6.l T5_5.r suffix2640 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.r T4_6.l T5_5.r ([4518042146399070314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_1_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.r T4_6.r T5_5.l suffix2641 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_1.r T4_6.r T5_5.l ([4608026385012684762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_1_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.r T4_6.r T5_5.r suffix2642 = some suffix2643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_1.r T4_6.r T5_5.r ([4608184765749069522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2643
  | decide +kernel

theorem ok_root_1_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_11 T2_3 T3_1 T4_6 T5_5 suffix2163 = some suffix2643 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_3 T3_1 T4_6 T5_5 suffix2164 = some suffix2643
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2175)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2173)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2173)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2169)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2173)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2175)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2174)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2175)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2579)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2457)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2629)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2638)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2640)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2642)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix2643 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_6 ([0, 3680808683990115230, 3563908608328729070, 9, 3923985196551907090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix2156 = some suffix2648 := by
  have h12 : allH [] run_root_1_6 suffix2648 = some suffix2648 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

theorem ok_root_1_7 : run_root_1 T4_7 suffix2648 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([2938549346062309202, 0, 3537379591706149486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1872 = some suffix2651 := by
  have h12 : allH [] run_root_1 suffix2651 = some suffix2651 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix2651 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6890970752864102, 6724205989203406, 528735832629653502, 5641578055040942, 1783433834194190126, 0, 3397828411184613402, 0, 988966629940792814, 1061191444729973838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2661 = some suffix2668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([6820628189466174, 0, 6942413048827086, 0, 0, 5451217383227366, 989010705221648094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2668
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2668 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([7312995207761110, 21, 0, 6449720649051002, 5906992605515514, 17, 17, 17, 3332671328664380754, 4084782451621536198, 3725321313492476430, 3452118915224789982, 3064650768488564258, 2065747931650071002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2682 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 21, 6256000931068290, 3044667389457754906, 17, 3080468797309938282, 17, 3976686938842644598, 3208810315892809734, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2693 = some suffix2694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([6679029871158890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2694
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2694 = some suffix2694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2694
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2694 = some suffix2694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2694
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2694 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 2677631869021127718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_03
