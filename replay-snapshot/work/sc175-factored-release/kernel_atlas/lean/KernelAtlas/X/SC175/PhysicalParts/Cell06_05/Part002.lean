import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_05.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix2241 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_7 ([0, 8776407043657974, 683463809174859782, 0, 1034089730564976646, 1, 7260176884863158, 7137100302233630, 853400405377740806, 1966386252213985286, 2155106917530927110, 8012834092396990, 583888595349573638, 1742302267734335494, 2029631130837737478, 7524032907154642, 7295670007869950, 7225404250755518, 630387582398795782, 1516220593298251782, 0, 7895853603124874, 7707631040140298, 0, 6837419101508582, 6459750082302142, 1722567418987958278, 7215736195118770, 7057741821867146, 6952227335230594, 8256519396504738, 439859819301982214, 21, 7108939262456858, 1886168225204052774, 8803206401660490, 0, 8267705231783458, 7951355720635150, 1220263719744372742, 7805472827594650, 7550670000616786, 99078364361351502, 7796839838439306, 0, 7488500382341242, 7277643518088906, 0, 563, 971, 563, 21, 7593195444619242, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_10_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.l suffix2297 = some suffix2313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.l ([0, 485270725666336774, 746431047914221574, 2696668371120472070, 3156052747123220486, 7409087226401678, 277457741373502422, 2390588975295410350, 8557855715595650, 485798472343524922, 2157221868579726570, 2616588703751415242, 7857875774117834, 7950182787831922, 1580759952973752290, 2292328023693338954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2313
  | decide +kernel

theorem ok_root_10_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.r suffix2313 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.r ([0, 1098032604255581954, 3093837996137899714, 8134779786328426, 2958367981058959930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_10_10_8_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l ([1160076162231554054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_10_10_8_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r suffix2320 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r ([1299564588080525318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_10_10_8_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l suffix2321 = some suffix2322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l ([1560509449736687622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2322
  | decide +kernel

theorem ok_root_10_10_8_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r suffix2322 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r ([1659430311830966278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_10_10_8_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l suffix2323 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l ([2533813768570904582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_10_10_8_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r suffix2324 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r ([2758905634314977286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_10_10_8_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l suffix2325 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_10_10_8_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r suffix2326 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_10_10_8_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l suffix2327 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l ([169037954067460110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_10_10_8_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r suffix2328 = some suffix2333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r ([0, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2333
  | decide +kernel

theorem ok_root_10_10_8_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l suffix2333 = some suffix2334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l ([997286886461935622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2334
  | decide +kernel

theorem ok_root_10_10_8_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r suffix2334 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r ([1141120590996426758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_10_10_8_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l suffix2335 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l ([2326533184309559302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_10_10_8_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r suffix2336 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r ([2731645658043781126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_10_10_8_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l suffix2337 = some suffix2338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l ([2371103640404074502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2338
  | decide +kernel

theorem ok_root_10_10_8_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r suffix2338 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r ([2605061959467204614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_10_10_8_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l suffix2339 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l ([8065739143238054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_10_10_8_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r suffix2340 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r ([53145835680035222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_10_10_8_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l suffix2341 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l ([664865479100747782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_10_10_8_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r suffix2342 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r ([0, 33403160974176854, 51382375052833454, 1, 1, 1, 1, 1, 1, 971, 6240731249029998, 141023359621067094, 167983384700563878, 971, 971, 971, 971, 6900239943914858, 6873877384328610, 6504622419915590, 6469455177364366, 52226799202685726, 61181221807043462, 1, 402786291357126878, 6785796371125738, 6750646316840458, 6434142056846346, 6381391234962482, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_10_10_8_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l suffix2375 = some suffix2376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l ([2057677206228500486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2376
  | decide +kernel

theorem ok_root_10_10_8_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r suffix2376 = some suffix2377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r ([2454108090282131462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2377
  | decide +kernel

theorem ok_root_10_10_8_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l suffix2377 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l ([2490184807299125254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_10_8_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r suffix2378 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r ([0, 1, 1, 971, 971, 971, 971, 971, 971, 971, 1660538901937233926, 1624518978111148038, 1, 1, 1, 1, 1, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_10_10_8_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l suffix2403 = some suffix2404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l ([630500792863548302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2404
  | decide +kernel

theorem ok_root_10_10_8_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r suffix2404 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r ([0, 971, 971, 5, 971, 1840715404230522086, 971, 971, 971, 971, 971, 971, 971, 7225282611263786, 7198937239943474, 971, 6943945371473890, 971, 7656230486145530, 971, 971, 7084476604750130, 7058131250207026, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_10_10_8_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l suffix2433 = some suffix2466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l ([0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 563, 971, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2466
  | decide +kernel

theorem ok_root_10_10_8_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r suffix2466 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r ([0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_10_10_8_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l suffix2499 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l ([1184444127127007358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_10_10_8_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r suffix2500 = some suffix2524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r ([0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2524
  | decide +kernel

theorem ok_root_10_10_8_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l suffix2524 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l ([0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 563, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_10_10_8_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r suffix2552 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r ([0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_10_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.l suffix2318 = some suffix2585 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.l suffix2319 = some suffix2585
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_10_10_8_b2_b0
            · exact ok_root_10_10_8_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
            · exact ok_root_10_10_8_b2_b2
            · exact ok_root_10_10_8_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
            · exact ok_root_10_10_8_b2_b4
            · exact ok_root_10_10_8_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_10_10_8_b2_b6
            · exact ok_root_10_10_8_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_10_10_8_b2_b8
            · exact ok_root_10_10_8_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_10_10_8_b2_b10
            · exact ok_root_10_10_8_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_10_10_8_b2_b12
            · exact ok_root_10_10_8_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_10_10_8_b2_b14
            · exact ok_root_10_10_8_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_10_10_8_b2_b16
            · exact ok_root_10_10_8_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
            · exact ok_root_10_10_8_b2_b18
            · exact ok_root_10_10_8_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
            · exact ok_root_10_10_8_b2_b20
            · exact ok_root_10_10_8_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
            · exact ok_root_10_10_8_b2_b22
            · exact ok_root_10_10_8_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_10_10_8_b2_b24
            · exact ok_root_10_10_8_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_10_10_8_b2_b26
            · exact ok_root_10_10_8_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_10_10_8_b2_b28
            · exact ok_root_10_10_8_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
            · exact ok_root_10_10_8_b2_b30
            · exact ok_root_10_10_8_b2_b31

theorem ok_root_10_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.r suffix2585 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.r ([0, 1479594189463834630, 1758351173925253126, 3029042249450962950, 2812394933882413062, 5, 1298438688962506758, 3262841204587556870, 2866015462245711878, 449348072980345454, 998681347750728598, 0, 69370385232892670, 726851796147671046, 1, 5, 194961001974485486, 393321669948600366, 1014518973908799494, 969399483454156806, 6856310909367762, 6443084019438542, 6425508954534922, 79169231940998118, 97174834240025666, 393743907646427462, 393717519275086262, 6724292355569194, 159, 6346241189065818, 159, 6874014781502618, 159, 213415204707250662, 159, 1015820931328634918, 3012738826397388806, 3575591575649153422, 0, 1, 1, 2997775741191450926, 3051431921419547306, 1, 2370233377034788870, 4068766241326579718, 1, 1, 1588516655006535686, 1570581515471409158, 1974673523895988230, 1956615187770511366, 4610671540677623918, 4610627456948855110, 1, 1, 1160366887544696838, 1160366947410210822, 3142018992067887110, 3281168652329546102, 3503321974505590790, 4610306026336010758, 3543199625294114822, 3898640694494658566, 3578159602048430798, 0, 5, 5, 7647477225404962, 1998086587639919982, 5, 971, 0, 5, 971, 971, 971, 971, 6609865962665594, 159, 159, 971, 159, 971, 159, 5, 6187757038351698, 971, 159, 971, 159, 0, 0, 971, 971, 2156547434468078930, 971, 2507014914820797758, 971, 2966922439507833854, 971, 2236618441471555162, 971, 2610891615488701790, 3601951719374984722, 0, 971, 2754062203043705806, 971, 2288917852367925254, 971, 971, 3770851573352333318, 971, 5, 971, 971, 971, 971, 971, 971, 2691368058215199802, 971, 159, 971, 3232313983646036666, 971, 971, 971, 971, 971, 159, 971, 971, 971, 971, 0, 159, 159, 3249849149641716750, 3506224685543060198, 159, 159, 2911907486585845058, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_10_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.l suffix2730 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.l ([3102404005685986474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_10_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.r suffix2731 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.r ([3493680611122972522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_10_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.l suffix2732 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.l ([0, 3915898541429571590, 4611251262461510046, 1, 3880714791057907718, 4070519596599575610, 4106161365240514018, 3979907598397251590, 4610314162207768622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

theorem ok_root_10_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.r suffix2741 = some suffix2748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.r ([0, 4610943261506937702, 4258981666029961222, 4610209329484652670, 4123907482694870786, 4609970993985462870, 4609750979709895686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2748
  | decide +kernel

theorem ok_root_10_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.l suffix2748 = some suffix2749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.l ([8334330992523242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2749
  | decide +kernel

theorem ok_root_10_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.r suffix2749 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_10_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.l suffix2750 = some suffix2908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.l ([0, 6573467700646846, 195372653786166270, 204248654930768070, 546135056809193814, 1893904982092280270, 2524047748944343798, 2091545620055658502, 2505454204159709230, 5905059577492430, 1749033935606788926, 2235070529519277122, 8502044847441562, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 62729345054840122, 1449376234432243274, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 6889894441146434, 6705021869005034, 6573613276132994, 6256902463411930, 403775862009567578, 1560769957278378554, 412089106889790666, 1280781822014723698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2908
  | decide +kernel

theorem ok_root_10_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.r suffix2908 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.r ([0, 2910412797755207990, 0, 971, 0, 971, 5, 971, 971, 159, 5, 971, 971, 5, 0, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 159, 971, 5781810478716778, 2136069626087536666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_10_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.l suffix2953 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_10_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.r suffix2954 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_10_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.l suffix2954 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.l ([0, 3362737573647222690, 13, 3790447597711860638, 3889210129812981090, 3182083415799023362, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_10_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.r suffix2961 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.r ([0, 13, 0, 971, 971, 971, 971, 971, 971, 971, 3942848704588654482, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_10_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.l suffix2973 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.l ([0, 620809510867224906, 1043980552504035714, 2228778196279536146, 8205466617252458, 278438915876047626, 1913771825773530238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_10_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.r ([1580614674367924810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_10_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.r T5_8.l suffix2981 = some suffix3223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.r T5_8.l ([0, 8434933591996050, 494629921536235338, 8013039692952374, 1589677330240233714, 1625797945194743386, 0, 1517069413451475466, 1580049387950893610, 17, 1579978787278359482, 971, 1336828636973804194, 971, 3156967615886412642, 1597975670911200130, 1345791735504169946, 1417805323307183058, 17, 1472676344481062966, 0, 1165921146553050898, 1255861094625920906, 836781121754951750, 809715543299240174, 3503797993735276250, 3557841094606751578, 1, 4314164675959070726, 971, 971, 563, 971, 971, 971, 971, 971, 1336872711928121946, 1399861491110496890, 563, 1053128794189711426, 2679331527033465634, 2994891561983199266, 3003898692350781610, 563, 1165639169064921818, 563, 2400416729427096090, 2553345017956838306, 2598293001760779194, 563, 2805740236752102026, 7889078338091026, 689047702687438786, 0, 563, 971, 563, 563, 563, 563, 563, 563, 971, 971, 563, 971, 563, 971, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 7233967110658338, 563, 563, 563, 563, 563, 563, 0, 971, 7023084342401042, 971, 6741738563008170, 971, 971, 563, 971, 971, 971, 971, 971, 971, 971, 971, 971, 7330792660457786, 7330826969864530, 563, 7075826498869266, 563, 7744191282100818, 563, 7366114421274730, 7234001420065082, 7225239636457802, 7014185275013154, 6987831313741874, 971, 971, 563, 971, 0, 971, 971, 0, 971, 1372804373966629958, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 1237652550709349430, 2454036912987835710, 971, 971, 971, 971, 0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 971, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 0, 971, 971, 563, 971, 971, 971, 563, 971, 971, 971, 563, 971, 971, 971, 563, 971, 563, 971, 563, 563, 563, 971, 563, 563, 563, 971, 563, 563, 563, 971, 563, 563, 566713663334689090, 944866305178798474, 8329432065586906, 395506852348147594, 1949423473124207138, 1373508791552902906, 1742478204907751402, 8196940947753506, 377430395855973002, 7889258617616386, 7977279283206298, 1634259193850579874, 0, 563, 563, 563, 0, 563, 1134061023316413470, 563, 563, 2174734803182030110, 563, 563, 563, 971, 563, 563, 563, 971, 563, 563, 1255649305493154934, 563, 563, 563, 563, 1116028946721508534, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix3223
  | decide +kernel

theorem ok_root_10_10_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.l suffix3224 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.l ([953803303193417698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_10_10_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.r suffix3225 = some suffix3226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.r ([1372497086237247578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3226
  | decide +kernel

theorem ok_root_10_10_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.l suffix3226 = some suffix3259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.l ([0, 7269503418603498, 9, 6917797594043962, 159, 7771017530693618, 106823769463797818, 7181920605222146, 7181937676047706, 7128723165100034, 159, 159, 159, 7507014816454698, 159, 6979473261573522, 159, 9, 9, 7287026893576194, 9, 9, 9, 7744534821042242, 34774919979301010, 7462828259875186, 159, 7172652065454098, 159, 233029682649360978, 159, 7533342965962858, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3259
  | decide +kernel

theorem ok_root_10_10_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.r suffix3259 = some suffix3269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.r ([0, 159, 159, 159, 159, 159, 159, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3269
  | decide +kernel

theorem ok_root_10_10_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.l suffix3269 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.l ([2336812016936986658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_10_10_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.r suffix3270 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.r ([2624822284604713138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_10_10_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.l suffix3271 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.l ([0, 1345827443862759410, 1453816983407118418, 782667557012787614, 773669144984400470, 3611884195461449690, 3638852939224008802, 4584565233767751686, 4611551509427478806, 2841711222485676302, 2980377209669153594, 3066188118215008262, 159, 3256099262767976866, 3782910016395079958, 4611348933700337798, 4611199262470455750, 1453843071038130834, 9, 1134087952761735330, 1228584294199953650, 2688241934905305906, 9, 2976736296926849306, 2940549127283935610, 1246642346756762346, 1345668710461172474, 2792062603100307914, 159, 2634233794899921866, 2688188986548538330, 3233581990366695938, 3688181403124593154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_10_10_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.r suffix3304 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.r ([0, 9, 998725663222870982, 4611516178733023838, 159, 159, 159, 3723505718301553418, 4611084767010104078, 159, 9, 9, 2931409935094344146, 159, 159, 159, 2742152965700226018, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_10_10_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.l suffix3323 = some suffix3338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.l ([0, 7269323021392226, 159, 422180617890573186, 7717863057103474, 43746668573735570, 7137338860927322, 7497857962711658, 7489087538854554, 7568295308876426, 422206997579705210, 530258165609769850, 7427523662109282, 151938337868745674, 269005496951598026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3338
  | decide +kernel

theorem ok_root_10_10_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.r suffix3338 = some suffix3339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.r ([827460307536452050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3339
  | decide +kernel

theorem ok_root_10_10_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.l suffix3339 = some suffix3372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.l ([0, 159, 159, 159, 159, 7295797191571554, 159, 159, 159, 6899930546608186, 159, 159, 159, 971, 159, 159, 159, 7330861270882658, 159, 159, 159, 7753021634214522, 159, 159, 159, 7216477852842338, 159, 159, 159, 7568235212929658, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3372
  | decide +kernel

theorem ok_root_10_10_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.r suffix3372 = some suffix3387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.r ([0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3387
  | decide +kernel

theorem ok_root_10_10_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.l suffix3387 = some suffix3388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.l ([2085162491896915746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3388
  | decide +kernel

theorem ok_root_10_10_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.r suffix3388 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.r ([2480300788832794634] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
