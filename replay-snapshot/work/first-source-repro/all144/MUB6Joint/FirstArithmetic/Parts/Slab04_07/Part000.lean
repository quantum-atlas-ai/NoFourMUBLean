import MUB6Joint.FirstArithmetic.Parts.Slab04_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_7.v).add v.v) T1_4 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3344400600252522502, 3011091066899988486, 2969952427816817402, 0, 0, 0, 0, 2634604364998262862, 2409424615347725070, 2913827413171650766, 2634604442332152462] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 4610526334776508758, 0, 0, 3871566230279843846, 2778130018576973830, 3300979248526417926] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix18 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4609224890673672734, 4609910003035681486] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix20 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 1743782949393791342] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix23 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 9, 2911456427571014678, 0, 2758044267387177674, 2640335268391991954, 9, 2668130484255066890, 2442510990293678706, 9, 2749125183682295490, 2902309388511343278, 9, 0, 9, 9, 9, 9, 9, 9, 3518827582763799382, 9, 9, 9, 9, 9, 9, 5, 9, 9, 2793826894061230258, 9, 5, 9, 9, 9, 2703974528960744442, 2577214393195277366, 9, 0, 9, 2964646943243196698, 9, 9, 0, 1928225992774515074, 2568313060909380850, 2352553544919282818, 2451166771365803306, 0, 9, 3100659933212036454, 0, 2758079391629634354, 2442387887940954906, 2650168827943840658, 2208499671401241386, 1, 1416244154235911230, 9, 2569121729917220946, 9, 0, 9, 5, 5, 9, 9, 9, 9, 9, 5, 5, 9, 9, 9, 5, 5, 9, 2415823291877120546, 9, 9, 9, 5, 5, 9, 9, 9, 9, 2128085368085641674, 2704027159489948790, 2352298191538228318, 2326093530913336814, 1, 9, 0, 9, 5, 5, 5, 9, 5, 5, 5, 2173077280814971498, 0, 1217096944615160554, 5, 0, 5, 1388730464923023690, 5, 5, 1938591600032609962, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1086971578656224866, 826527578582939930, 0, 5, 5, 5, 5, 5, 5, 1060556403585841554, 6011173753198418, 1614738972375584766, 613889122087075838] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_7.v).add T3_7.v).add v.v) T1_4 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix161 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([3933010263822238778] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix162 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 9, 0, 9, 9, 9, 9, 9, 9, 3493946334705771914, 0, 9, 9, 9, 9, 9, 0, 2587206351141292866, 0, 2370409570408991782, 9, 2316296147870784042, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 2605088851205401202, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2937633883873504218, 9, 9, 2766813912001096338, 9, 9, 9, 0, 2532086098074446910, 2289248161827212138, 9, 2523026263995931202, 9, 2298246685248444754, 2477814354451733234, 2883740299235998378, 17, 2739924298582006162, 2513904844381255922, 0, 9, 9, 9, 9, 9, 2568998799363021050, 9, 2317202145452070642, 9, 9, 9, 0, 9, 2135985277527095554, 9, 2244142097457944386, 9, 2830348577685893366, 9, 0, 9, 2820883693377411170, 9, 9, 9, 9, 9, 9, 9, 2991677354280392858, 9, 2829917323861038986, 9, 9, 9, 9, 0, 9, 9, 9, 9, 0, 0, 2506054752265925262, 2243909224339863042, 2793915520770896558, 2217067767415173438, 1694153058365209074, 0, 2549775518144656970, 2315997699268146434, 3000755407879664438, 2522964924703961518, 2920060393822851590, 2370172717161771070, 2585892267696846114, 3180551754227905486, 3063858630777369230, 2649074596279480526, 1893036833252569766, 0, 2370172741987857326, 2974165170642743622, 2496370195098873862] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_7.v).add T4_3.v).add v.v) T1_4 T2_7 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix291 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_5 ([0, 9, 3782051723072048854, 0, 9, 9, 9, 9, 9, 9, 9, 2786004869556612678, 3272728224444558154, 2921025880994794346, 2840878566024621422, 2498161650346847654, 9, 2048324196293840806, 3157019177406097882, 0, 9, 9, 9, 3129048644836698554, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2544344677883735246, 2111322853758250190, 2895433502317668194, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2085162904279575138, 1553492479878957962, 9, 9, 855653147446222238] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_7_3_6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.l T4_3.l T5_6.l suffix364 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.l T4_3.l T5_6.l ([0, 9, 9, 1, 1, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_7_3_6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.l T4_3.l T5_6.r suffix376 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.l T4_3.l T5_6.r ([0, 9, 1875330038818893110, 9, 1767226124295887794, 9, 1096550136163941638, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_7_3_6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.l T4_3.r T5_6.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.l T4_3.r T5_6.l ([2029190765387091254] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_7_3_6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.l T4_3.r T5_6.r suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.l T4_3.r T5_6.r ([853619630486748326] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_7_3_6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.r T4_3.l T5_6.l suffix387 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.r T4_3.l T5_6.l ([2326340646151048318] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_3_6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.r T4_3.l T5_6.r suffix388 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.r T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_3_6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.r T4_3.r T5_6.l suffix388 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.l T3_7.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_3_6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.r T4_3.r T5_6.r suffix388 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.l T3_7.r T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_3_6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.l T4_3.l T5_6.l suffix388 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.l T4_3.l T5_6.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_7_3_6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.l T4_3.l T5_6.r suffix389 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.l T4_3.l T5_6.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_7_3_6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.l T4_3.r T5_6.l suffix408 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_7_3_6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.l T4_3.r T5_6.r suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.l T4_3.r T5_6.r ([2011070942611126850] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_7_3_6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.r T4_3.l T5_6.l suffix409 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_7_3_6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.r T4_3.l T5_6.r suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.r T4_3.l T5_6.r ([1022316703525566126] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_7_3_6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.r T4_3.r T5_6.l suffix410 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.l T2_7.r T3_7.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_7_3_6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.r T4_3.r T5_6.r suffix410 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.l T2_7.r T3_7.r T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_7_3_6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.l T4_3.l T5_6.l suffix410 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.l T4_3.l T5_6.l ([0, 9, 2451904702244867246, 1, 1, 9, 2217999134037159014, 9, 1632865107596471774, 9, 9, 9, 9, 9, 9, 9, 9, 2830294482118536318, 2586651827914091790, 2470340162168491550, 1, 2632435277346147250, 2307771836083981358, 2119420151306595734, 1650650421140839950, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_7_3_6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.l T4_3.l T5_6.r suffix443 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.l T4_3.l T5_6.r ([0, 2037072468462505334, 1, 1659139724648795414, 1, 9, 1983046942429879274, 9, 1343940080615005510, 9, 1659166155877899130, 9, 907469294788853030, 2234663349448392206, 1, 1793754960462486790, 950671980196003302, 880033928465489694, 2559779892580367306, 5, 2181776256036658390, 5, 2352904675280354066, 1856919773174635370, 1884829046189259870, 1123307602029796670] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_7_3_6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.l T4_3.r T5_6.l suffix469 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.l T4_3.r T5_6.l ([1381145704116080638] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_7_3_6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.l T4_3.r T5_6.r suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.l T4_3.r T5_6.r ([826545050006346814] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_7_3_6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.r T4_3.l T5_6.l suffix471 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.r T4_3.l T5_6.l ([0, 9, 9, 9, 1151384791084977662, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1956869494717578026, 0, 9, 9, 1, 1, 9, 9, 9, 1, 9, 9, 1, 9, 9, 2075276189675294254, 1390478563822465014, 1, 1, 1715446136013344206, 900154158028795830, 891418835161362430, 1, 9, 9, 9, 1, 9, 9, 9, 9, 1088140452759338358, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1497951208347924946, 1071036226539125762, 332072543323561142, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_7_3_6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.r T4_3.l T5_6.r suffix581 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.r T4_3.l T5_6.r ([0, 1173173465120500942, 9, 1281251042904857386, 9, 1262805442564185050, 78921192303279758, 574291609143368314, 7259517594549278, 2118999098482842194, 1470032606664432242, 1542854661930974186, 592296442760813750, 1840083965230291322, 1015609085174348154, 1124345515236146034, 7259705977920550] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_3_6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.r T4_3.r T5_6.l suffix598 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.l T3_7.r T4_3.r T5_6.l ([0, 485769335436328958, 1, 8625746590514742, 21, 9, 1390329644421700894, 917772878382120166] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_7_3_6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.r T4_3.r T5_6.r suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.l T3_7.r T4_3.r T5_6.r ([439543122540624450] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_7_3_6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.l T4_3.l T5_6.l suffix607 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.l T4_3.l T5_6.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_7_3_6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.l T4_3.l T5_6.r suffix608 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.l T4_3.l T5_6.r ([0, 9, 2406868852000619042, 9, 1983811669946792802, 9, 9, 9, 1758878090851949370, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2568743214449482370, 9, 5, 9, 2370892797180139994, 9, 1920831566598462290, 9, 9, 9, 5, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_7_3_6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.l T4_3.r T5_6.l suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.l T4_3.r T5_6.l ([2452572827357637354] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_7_3_6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.l T4_3.r T5_6.r suffix642 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.l T4_3.r T5_6.r ([899840741783891966] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_7_3_6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.r T4_3.l T5_6.l suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.r T4_3.l T5_6.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_3_6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.r T4_3.l T5_6.r suffix644 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.r T4_3.l T5_6.r ([0, 9, 9, 9, 9, 9, 9, 9, 2173016008811592002, 9, 1659877995167677178, 9, 9, 9, 1362904439990811306, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_7_3_6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.r T4_3.r T5_6.l suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_4.r T2_7.r T3_7.r T4_3.r T5_6.l ([2128507013614975634] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_7_3_6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.r T4_3.r T5_6.r suffix666 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_4.r T2_7.r T3_7.r T4_3.r T5_6.r ([0, 9, 998173953198963830, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_3_6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_7.v).add T4_3.v).add T5_6.v) T1_4 T2_7 T3_7 T4_3 T5_6 suffix363 = some suffix670 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_7 T3_7 T4_3 T5_6 suffix364 = some suffix670
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix410)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix388)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix376)
            · exact ok_root_7_3_6_b0
            · exact ok_root_7_3_6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_7_3_6_b2
            · exact ok_root_7_3_6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix388)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix388)
            · exact ok_root_7_3_6_b4
            · exact ok_root_7_3_6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix388)
            · exact ok_root_7_3_6_b6
            · exact ok_root_7_3_6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix409)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix408)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
            · exact ok_root_7_3_6_b8
            · exact ok_root_7_3_6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix408)
            · exact ok_root_7_3_6_b10
            · exact ok_root_7_3_6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix410)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix409)
            · exact ok_root_7_3_6_b12
            · exact ok_root_7_3_6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix410)
            · exact ok_root_7_3_6_b14
            · exact ok_root_7_3_6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix607)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix443)
            · exact ok_root_7_3_6_b16
            · exact ok_root_7_3_6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix470)
            · exact ok_root_7_3_6_b18
            · exact ok_root_7_3_6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix581)
            · exact ok_root_7_3_6_b20
            · exact ok_root_7_3_6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
            · exact ok_root_7_3_6_b22
            · exact ok_root_7_3_6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix643)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix641)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
            · exact ok_root_7_3_6_b24
            · exact ok_root_7_3_6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix642)
            · exact ok_root_7_3_6_b26
            · exact ok_root_7_3_6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
            · exact ok_root_7_3_6_b28
            · exact ok_root_7_3_6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix666)
            · exact ok_root_7_3_6_b30
            · exact ok_root_7_3_6_b31

theorem ok_root_7_3_7 : run_root_7_3 T5_7 suffix670 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_7 ([0, 825806874262633050, 0, 1713781277841897138, 907979571263748474, 1433819284965833050, 583122306751003546, 2046748402716055258, 1316778390719558978, 1335539846138927490, 466054985537288274, 1839943648649115378, 1097165922805266874, 826079356613817914, 538481954727655770, 1014694240103430890, 159775137808251522, 808108748957546786, 0, 1793693679903308186, 1051153405696801722, 1451886494393145634, 574176680113822650, 2325645952372643618, 1730757532378461586, 1677549328870054346, 5, 2127874760069789426, 1388844905291314434, 1452686195828644274, 493111836212721810, 5, 5, 1802762426131675418, 1033200528332422050, 5, 5, 5, 5, 2370752300210566938, 1811822394306721114, 1740661261944535530, 997180511040305346, 1105196988867016202, 0, 5, 673923679200893898, 1, 5, 1052005887876488178, 5, 21, 0, 1078554158769477858, 1930068409164609274, 862346467900126322, 1209782275998652890, 21, 1424917681802311762, 574246980214061890, 1033570947644143538, 16223079336246050, 2163956307877074626, 1487950528229930170, 1515780528127220146, 556197432396871858, 1966123542923114138, 1042516798232065082, 1263851791086746018, 7171986119661810, 0, 862705763280222322] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix742 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix743 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix743 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix743 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix291 = some suffix743 := by
  have h12 : allH [] run_root_7_3 suffix743 = some suffix743 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

theorem ok_root_7_4 : run_root_7 T4_4 suffix743 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0, 7087333575040770] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix746 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([21, 4830704117010306, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix749 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix752 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([1738396819864374138] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix161 = some suffix753 := by
  have h12 : allH [] run_root_7 suffix753 = some suffix753 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix753 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 2913828259111612802, 0, 2047906373820998610, 0, 0, 2048731303216252394, 0, 0, 1570875148828940074, 881494977555003386, 189008333744880282, 0, 707063201591196006, 1125899464999495046, 0, 0, 0, 0, 0, 0, 635015221117643674, 1513216332952136090, 5382709306002614, 392304559081475318, 896224630486421286, 2378095736149123070, 0, 0, 4418994414836424206, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix785 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([4608237879130366022, 1133485345757731706, 0, 0, 0, 520345697376017582, 1705318872296463090, 1352746470964469214, 2370087807705161162, 0, 3270754304692066774, 0, 3852497069897948614, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix801 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4608549461878440022, 3951674462069055494, 3172798236031336454, 1948874106518640858, 5, 5, 5, 0, 0, 0, 4052072861597176566, 4078803611879284742, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix814 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3663751785838796806, 3118843207122001926, 3618847456049176582, 2551609470650777606, 2013020040328122942, 2309456840238306938, 0, 0, 3021455943090529442, 3381163499989329530] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_4.v).add T2_7.v) T1_4 T2_7 L3 L4 L5 suffix0 = some suffix824 := by
  have h12 : allH [] run_root suffix824 = some suffix824 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab04_07
