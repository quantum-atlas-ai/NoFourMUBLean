import MUB6Joint.FirstArithmetic.Parts.Slab06_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_11.v).add v.v) T1_6 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8794091616586862, 8715133482806010, 1382013960669564430, 2002934479254752486, 8555953857457798, 8450770489977950, 1071186524815519742, 1804824499931508406, 7830225637576078] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([891708759848270906, 8387648120609090, 72053623658219954, 21, 2525229406122683582, 9, 7601613286681410, 2056626535436438870, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix18 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([782927053884235142, 2063603340349181950, 7327522529794514, 0, 166727293239512830, 3380333261585653038, 0, 0, 21, 21, 3443111192057355726, 0, 9, 1625086978211242406] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix32 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 3555041519868058450, 0, 3474890440985078950, 3407301537080314910, 4123356813926210402, 0, 9, 3943581092213394066, 4196437086923761690, 4006763960967653570, 4385896993522279498, 4611498371924983982, 13, 0, 2589160372281962838, 2326992138487373830, 3731716073021256422, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 4311971600665680226, 0, 1, 417561478342381574, 1, 0, 1534478434446973106, 0, 3245962294122590214, 2885155329484386310, 3020509110375280934, 3336109259275161606, 2966237740741160966, 3110607542632313078, 2759467732834365446, 0, 1, 3074385824305762310, 1, 1, 3218862321392234502, 3128676383320371206, 2930007140338282502, 3164413965044166662, 3119088230293237766, 2930579349670350854, 2894489289287950342, 0, 1, 1, 1, 2678271032539738174, 1, 1, 0, 0, 0, 3264111670733042462, 3548120870335206134, 3264120672728642382, 3237274498607953730, 2949123734369202734, 2958112894835857186, 0, 3538796767699005670, 3390151957572521990, 3425807719903789062, 3399239015884714742, 0, 3309020887931416974, 3119623258731704886, 3398609417757782198, 9, 3245975084107559510, 3601562169298120910, 3065562625405350598, 3371500099258544494, 3318067119513400466, 3808674228190835542, 0, 3735826171795795974, 3764293055448135154, 3548324254325051398, 3530143425991589894, 0, 1, 3002740740603244766, 1, 3291335432767271486, 3800066895747272710, 1, 3390222154870099974, 3048106937573961926, 3290963449537449990, 3453984297000628926, 3854436280028254678, 2858643299122540926, 3164580884770525190, 3147273209879982902, 3872256636613554302, 1, 3575574027251204102, 2543668462694109190, 1, 2868603981167325470, 3327418256388665350, 0, 1, 1, 3335225811106328582, 4249799410431733766, 1, 3646475700420165638, 0, 3246422435342694050, 4241894209037129058, 17, 4044228588053119894, 0, 4610751529384342342, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_11.v).add T3_5.v).add v.v) T1_6 T2_11 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix161 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix161 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix161 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix161 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix162 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([1, 3264306650292838406, 3445056169900519430] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix165 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([3638254771987161094, 2202256649760208026] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix167 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([0, 638990098840399702, 8318098975526606, 872787938712427202, 0, 2777024034620044070, 5, 2786013615952491294, 5, 2344889688562594414, 1939336611682579706, 0, 2776497321431527606, 2929768838448804278, 3136336931378425910, 2785019992825918470, 2803958483462737926, 1, 2650263770751824462, 2911570082964435030, 0, 5, 5, 2831023657596219902, 3010877792544878806, 5, 5, 5, 5, 5, 5, 5, 2974752392995664174, 5, 5, 3118243479491178742, 2775942532134073378, 17, 0, 2678077209524039942, 1, 2542793140054520374, 2749624896647590110, 2542951740135698782, 2776813980729929734, 5, 2641441903144333630, 1, 1, 2101625245092802990, 2380479527315771398, 0, 1, 2911130665061642246, 1, 0, 5, 5, 2838364865662284166] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

noncomputable def run_root_5_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_5.v).add T4_8.v).add v.v) T1_6 T2_11 T3_5 T4_8 v

theorem ok_root_5_8_0 : run_root_5_8 T5_0 suffix226 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_0 ([0, 3968488134490112006, 3269620385177585082] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_1 : run_root_5_8 T5_1 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_2 : run_root_5_8 T5_2 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_3 : run_root_5_8 T5_3 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_4 : run_root_5_8 T5_4 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_5 : run_root_5_8 T5_5 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_6 : run_root_5_8 T5_6 suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_5_8_7 : run_root_5_8 T5_7 suffix229 = some suffix230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_7 ([2255966567622872694] ++ tail) = some tail from by
      intro tail
      rfl) suffix230
  | decide +kernel

theorem ok_root_5_8_8 : run_root_5_8 T5_8 suffix230 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_8 ([1301290485198147582] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_5_8_9 : run_root_5_8 T5_9 suffix231 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_9 ([1345569142612618318] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_5_8_10 : run_root_5_8 T5_10 suffix232 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_10 ([0, 13, 13, 13, 2867411981931902210, 13, 13, 1813719203412457578, 2408273518752797930, 2453265534585636962, 2065621715508533042, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_5_8_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.l T4_8.l T5_11.l suffix245 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.l T4_8.l T5_11.l ([3281427003663708918] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.l T4_8.l T5_11.r suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.l T4_8.r T5_11.l suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.l T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.l T4_8.r T5_11.r suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.r T4_8.l T5_11.l suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.r T4_8.l T5_11.r suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.r T4_8.r T5_11.l suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.l T3_5.r T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.r T4_8.r T5_11.r suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.l T3_5.r T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_5_8_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.l T4_8.l T5_11.l suffix246 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.l T4_8.l T5_11.l ([3452976940317446150] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_5_8_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.l T4_8.l T5_11.r suffix247 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.l T4_8.l T5_11.r ([3618723117534961670] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_5_8_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.l T4_8.r T5_11.l suffix248 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.l T4_8.r T5_11.l ([3407975879373555090] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_5_8_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.l T4_8.r T5_11.r suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_5_8_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.r T4_8.l T5_11.l suffix249 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.r T4_8.l T5_11.l ([3028749921662727386] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_5_8_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.r T4_8.l T5_11.r suffix250 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.r T4_8.l T5_11.r ([3842253115657593526] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_5_8_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.r T4_8.r T5_11.l suffix251 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.l T2_11.r T3_5.r T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_5_8_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.r T4_8.r T5_11.r suffix251 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.l T2_11.r T3_5.r T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_5_8_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.l T4_8.l T5_11.l suffix251 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.l T4_8.l T5_11.l ([0, 2966289619408122630, 3209159003372253638, 13, 3529142738127680278, 13, 3055754982402814710, 3083145903746315370, 3298879409372525510, 2903204160352547718, 3182023253749133918, 3101617097747199258, 3520012650878596106, 2749870486669227114, 3019585623846548350, 13, 3298940265045161226] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_5_8_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.l T4_8.l T5_11.r suffix268 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.l T4_8.l T5_11.r ([0, 3528211731018936590, 3343124144488182398, 3851898625508504610] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_5_8_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.l T4_8.r T5_11.l suffix272 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.l T4_8.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_5_8_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.l T4_8.r T5_11.r suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_5_8_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.r T4_8.l T5_11.l suffix273 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.r T4_8.l T5_11.l ([3648434674221919042] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_5_8_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.r T4_8.l T5_11.r suffix274 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.r T4_8.l T5_11.r ([3305982358913545490] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_5_8_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.r T4_8.r T5_11.l suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.l T3_5.r T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_5_8_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.r T4_8.r T5_11.r suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.l T3_5.r T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_5_8_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.l T4_8.l T5_11.l suffix275 = some suffix494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.l T4_8.l T5_11.l ([0, 2822376698798928374, 3137347674504687622, 3047850670502703926, 3565514385625444574, 2669060617217766166, 2947897247125205382, 13, 3299397207320425086, 2642470191362994318, 1, 2849938543596122622, 3281946240085323782, 2462123707309486590, 2777015608498073606, 13, 3209720842053120006, 2678252834763305598, 0, 1, 1, 2804318388392817262, 3236259851965296830, 2533944296160096758, 1, 2705151175631565550, 3074015813242450302, 1, 1, 1, 1, 1, 2462176672661631438, 2795065315665334278, 2524963669675078118, 2884812410722447406, 2750231332465406742, 3245135315706311030, 5, 2767621934664380646, 2651046510388573062, 3073875264522940958, 1, 1, 2444241610578325950, 2849117650607255558, 2191829148870111582, 1, 2363062399457555022, 2740925534769770582, 2894737225059136522, 0, 3056642734543598526, 21, 21, 2930427552977646626, 3443363402368414430, 13, 2777696566310335046, 3353801600756838406, 3002964173349745714, 21, 2669473810150847190, 3146468814988767462, 2867697855005250706, 3664566836826993254, 3038584466957137050, 3763110475470992206, 3399047843099408042, 21, 2903344485414991082, 3501743268977177550, 3200713537953421002, 4159329802320344666, 2705630279032107790, 3398758637974319294, 2994009750300874018, 4277276424852730614, 2579375515055944590, 3146345858396582302, 2831695446005355874, 3808567821223326646, 2515903157117121438, 0, 5, 2722629644162429254, 2623998352764695422, 2956825371518956102, 5, 5, 5, 2848642124730069774, 2254835382875058606, 1, 2399029460767601270, 2686873264176754902, 5, 2407518304982790398, 2335899823862969126, 2596695615475806654, 5, 5, 2569893678956934154, 2938652814974382806, 5, 5, 5, 2830460750651192222, 2137706702647063046, 2389486571934969950, 2290907971154080494, 2623708678997406022, 5, 5, 2227760733507023766, 2524506230290903598, 2678304778173273362, 0, 13, 3263096186239710102, 13, 13, 3118866563189437514, 2570280226273620854, 2975182418375340510, 13, 3398643335617835862, 13, 2839942402343432910, 13, 3200308978764477506, 2786145273435387226, 3307947636090205298, 3038434418038331154, 3843893042150897354, 2686969247426409938, 3154693204469609762, 13, 3609538658752788314, 2480173126529315858, 2957027445393322638, 2696424729639474642, 3484062314846483586, 2398993906810221746, 2812762620791092086, 13, 3245160351297172842, 2372276349906710830, 2696109698611523590, 2579898487621530254, 0, 1, 1, 2687976082752860870, 3390379698675027974, 2372504481649652078, 2732348936453566470, 2561708167511388998, 3237151483518365702, 1, 1, 17, 1, 1, 1, 2237730469820674502, 2642694492464091142, 2327670898376569166, 2795487631183990790, 2589002443823739782, 3584263146224381958, 2228406962960200190, 2669298661795319814, 2453683348929516534, 1747, 1, 1, 2139020713757610422, 2696993100880822278, 1814418828243759158, 2219044566251884550, 2039695231443186262, 1747, 2182900650646434462, 2551765417257332774, 2318267497112720482, 0, 2291298907960898102, 2651248701174935558, 2462470646101955558, 3038795059089625326, 2219140098740450038, 2524998266391621910, 13, 2831400777887461966, 1985326812602822854, 1, 2156489754675966614, 2525565417250394118, 9, 2173955162228158470, 13, 2399455436596949022, 2147192584613655230, 2552099277983707214, 2345421036129621130, 1747, 2075007378566148990, 2407808056453755270, 2255181917898650938, 1747, 1760190871820562734, 2101906780844462086, 1958419331968332574, 1747, 1696999670846321174, 1957756120776609798, 1895175423163806710, 1747] ++ tail) = some tail from by
      intro tail
      rfl) suffix494
  | decide +kernel

theorem ok_root_5_8_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.l T4_8.l T5_11.r suffix494 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.l T4_8.l T5_11.r ([0, 1, 21, 3271567705001299974, 3951584254831251462, 3474959935986122758, 1, 3483562154579197958, 3280812939463479302, 3482877458593779718, 0, 21, 3609584087648972806, 21, 4608477532390388198, 4041780744739377158, 21, 21, 3897471802350825478, 4409797178267779078, 4608943528069878638, 3262279314078429238, 3545184489371635718, 0, 3555373534542622726, 3451605801930584246, 21, 4248048601768391398, 3950665693547983878, 3825150076607426566, 4364382812773568518, 4608600154230428534, 3599758757279560006, 4264916417003114678, 4608181953474958342, 4580168193409151126, 1, 1, 0, 1, 21, 1, 1, 3718030921319776262, 1, 1, 1, 1, 1, 4393545240961949702, 21, 3118788983949090822, 1, 4141088274828197894, 4608175662159167742, 1, 1, 3308485766901743622, 1, 1, 1, 4277146255321264134, 3717083035642044422, 3879370560540254214, 2875348201948712966, 3162937159278542854, 0, 2983759636197593094, 1, 3627800324388163590, 2929584267463307270, 3271067187320684550, 3600567246914195462, 21, 1, 1, 2948038599807582214, 1, 2506518813671059462, 1, 2866859199784017926, 3298273580846153734, 3028549676815339526, 3464485172410867718, 1747, 4607726958638104766, 2956280753383051270, 3450626850746523654, 1747, 4562154254963417398, 2515464938440146950, 1, 1747, 3590709429992366086, 2407237638255808518, 2829741396706295814, 1747, 3536265952429195270, 3977486520673091590] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_5_8_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.l T4_8.r T5_11.l suffix593 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.l T4_8.r T5_11.l ([0, 3754849806815900770, 13, 3701118873360933566, 3272753541578294426, 2966829823054681858, 3917098139948275138, 13, 0, 13, 21, 13, 13, 3772292458754725906, 13, 13, 3483850976676698242, 21, 2687826548994668146, 0, 2822943333942474074, 3755250029274547070, 13, 3453236175583720430, 2417716125081171026, 3048360810703126926, 2778004094423537250, 4025624335949243690, 2903981738603202722, 4097470823611091402, 2642711387825206906, 4610464196546848082, 13, 3736866194471438698, 17, 3355177477002756654, 3647700200175478666, 2282713689258808618, 3048580712860615294, 2471732932086695794, 3300518408874600290, 3656197225909111226, 2462325510557955914, 0, 13, 3200801500145382554, 13, 13, 2813883359060619926, 13, 13, 2633501879479440302, 13, 2525459467973441218, 1747, 13, 3452879933496764778, 13, 1747, 13, 13, 2192465774926525842, 4547945137947173566, 13, 3020969776729040802, 2102226656670438938, 3925344480103191834, 13, 2795521514657753130, 13, 3227779117761489474] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_5_8_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.l T4_8.r T5_11.r suffix664 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.l T4_8.r T5_11.r ([0, 4610279732881866798, 4609601790225170654, 4609690732052522306, 4608784258455799370, 0, 3889686454021775366, 21, 4609444751309800794, 4610404127741456766, 21, 4610192635482370078, 4482501595409421150, 4438844485081765858, 21, 4123662785269733794, 0, 21, 3745395005022519302, 21, 3673152195150848006, 21, 21, 1747, 1747, 21, 21, 4429687555815079942, 4608096635841467094, 4609734516905359386, 4420213490075623430, 4607489628579181366, 4609338147774527786, 21, 4607770592245019898, 4014951528715524818] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_5_8_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.r T4_8.l T5_11.l suffix700 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.r T4_8.l T5_11.l ([0, 13, 2794475612444553990, 13, 9, 13, 2884986577056699078, 2353571080213361858, 2650202283614139294, 13, 0, 13, 2731732771562058678, 13, 13, 3019461958828029410, 2317832279252006234, 2686520982176265322, 13, 3055833150790825554, 13, 2578302529557230930, 13, 2496736685681800466, 2721907149478295210, 1993538145508914186, 2326215772600267302, 2119796852449220090, 0, 13, 2425787030140088886, 13, 13, 9, 13, 9, 9, 13, 9, 9, 2002844154144486466, 2290547220182725302, 13, 3612942440344536830, 13, 2182311175335703510, 13, 2443554648343000514, 9, 9, 1831957902629934298, 2029900782525780534, 9, 9, 9, 9, 9, 13, 2280809336013518386] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_5_8_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.r T4_8.l T5_11.r suffix759 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.r T4_8.l T5_11.r ([0, 3144991720513466758, 2974145317848223750, 3590917882188869638, 3063592967659844158, 3725098221404418950, 2811620224988467206, 3225015569089835014, 0, 2884372048824406022, 3537243743943913622, 9, 9, 3270908789693816838, 9, 2892913398830256134, 3463583444497334278, 3923695984944607494, 4003707493273559950, 2721521303071748518, 17, 3518046322722599862, 17, 2280951933390032902, 2766347920187326470, 3531931433484489702, 3553620653046988806, 9, 9, 9, 9, 3625405030827410174, 9, 3017417337938801962, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_5_8_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.r T4_8.r T5_11.l suffix794 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_6.r T2_11.r T3_5.r T4_8.r T5_11.l ([0, 13, 3100851495100479530, 13, 0, 13, 13, 13, 13, 13, 3982576258782488810, 13, 13, 13, 2363035213253027298, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_5_8_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.r T4_8.r T5_11.r suffix816 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_6.r T2_11.r T3_5.r T4_8.r T5_11.r ([0, 4257414584318755734, 4607495056225470578, 0, 4059599246753838226, 3519747834929651966, 4544596151065124902, 13, 9, 4608145932665218962, 4354988066236401666, 4608396655255383286, 4247417823161141658, 3744163123542549326, 4165837428735079690, 4545724125053909826, 4040281510878648826, 3216863597701490242, 3634412281788233506, 3833794744183102654, 3940727192920529770, 3886613723532089234, 3797978006559923350, 3269882615327853114] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_5_8_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_5.v).add T4_8.v).add T5_11.v) T1_6 T2_11 T3_5 T4_8 T5_11 suffix244 = some suffix840 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_11 T3_5 T4_8 T5_11 suffix245 = some suffix840
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix251)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_5_8_11_b0
            · exact ok_root_5_8_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_5_8_11_b2
            · exact ok_root_5_8_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_5_8_11_b4
            · exact ok_root_5_8_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_5_8_11_b6
            · exact ok_root_5_8_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix249)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix248)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix247)
            · exact ok_root_5_8_11_b8
            · exact ok_root_5_8_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix249)
            · exact ok_root_5_8_11_b10
            · exact ok_root_5_8_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix251)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix250)
            · exact ok_root_5_8_11_b12
            · exact ok_root_5_8_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix251)
            · exact ok_root_5_8_11_b14
            · exact ok_root_5_8_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix275)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix273)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix272)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix268)
            · exact ok_root_5_8_11_b16
            · exact ok_root_5_8_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix273)
            · exact ok_root_5_8_11_b18
            · exact ok_root_5_8_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix275)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix274)
            · exact ok_root_5_8_11_b20
            · exact ok_root_5_8_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix275)
            · exact ok_root_5_8_11_b22
            · exact ok_root_5_8_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix700)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix593)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix494)
            · exact ok_root_5_8_11_b24
            · exact ok_root_5_8_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
            · exact ok_root_5_8_11_b26
            · exact ok_root_5_8_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix794)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix759)
            · exact ok_root_5_8_11_b28
            · exact ok_root_5_8_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix816)
            · exact ok_root_5_8_11_b30
            · exact ok_root_5_8_11_b31

theorem ok_root_5_8 : run_root_5 T4_8 suffix226 = some suffix840 := by
  have h12 : allH [] run_root_5_8 suffix840 = some suffix840 := rfl
  have h11 := prepend (f := run_root_5_8) ok_root_5_8_11 h12
  have h10 := prepend (f := run_root_5_8) ok_root_5_8_10 h11
  have h9 := prepend (f := run_root_5_8) ok_root_5_8_9 h10
  have h8 := prepend (f := run_root_5_8) ok_root_5_8_8 h9
  have h7 := prepend (f := run_root_5_8) ok_root_5_8_7 h8
  have h6 := prepend (f := run_root_5_8) ok_root_5_8_6 h7
  have h5 := prepend (f := run_root_5_8) ok_root_5_8_5 h6
  have h4 := prepend (f := run_root_5_8) ok_root_5_8_4 h5
  have h3 := prepend (f := run_root_5_8) ok_root_5_8_3 h4
  have h2 := prepend (f := run_root_5_8) ok_root_5_8_2 h3
  have h1 := prepend (f := run_root_5_8) ok_root_5_8_1 h2
  have h0 := prepend (f := run_root_5_8) ok_root_5_8_0 h1
  exact h0

theorem ok_root_5_9 : run_root_5 T4_9 suffix840 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([3183725271576485342, 2643284043956756390, 1615688363407215910, 0, 0, 3291088996810681058] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix846 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix846 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix161 = some suffix846 := by
  have h12 : allH [] run_root_5 suffix846 = some suffix846 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix846 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2498607422565449734, 2489995540539842566, 2598573125657825470, 2499495388511310302, 0, 8731133499300050, 2891317629408032490, 3598382763123803434, 1768980661385144738, 531071228688575274, 8459531930250074, 8510509787134746, 564717976355973806, 0, 0, 2310282493575146266, 1823954315389930434, 1751280136942283530, 0, 0, 2352172038878836690, 2846280989614565330, 13, 2981441644044659282, 3138926684372212682, 2778717059117718582, 2219742459327876002] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix873 = some suffix883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([4608067353489389354, 0, 0, 3481287966127802586, 4022546797540984562, 4176588758844011414, 1914026724619987834, 2711173163800840346, 3324401199311447778, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix883
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix883 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([3465115300974365026, 0, 3546285665158768234, 9, 9, 9, 0, 4023940351219991414, 3636200603635832498, 3825351779395344010, 9, 4583012374079869238, 0, 3645101025709966962, 3500375436881422330, 3334493517758195906, 0, 3861652349061055562, 3425198631057663642, 3952392466662130670, 13, 3745147718647383322, 3451939114999076874, 3690041403125642946, 3942744643027981562, 3519440453110511578, 3808014246256703090, 3492216399178176530, 3897989189723223818, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix914 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2903670770838281406, 0, 2111172876169150462, 2921085743333402986, 0, 0, 0, 3056044199143131378, 3425612047755712602, 13, 3362500079944235218, 0, 3808814311992727634, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix929 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2895652942239505670, 0, 2274146741009784710, 2633907644959653886, 0, 1949879423910248446, 0, 0, 1616041133992665086, 0, 5, 2453309516081072642, 1993660879205272218] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix942 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2103090745774935198, 0, 2238101334488260446, 2616043054259593214, 1769225612596260862, 1544731855281651710, 0, 2588494172851805734, 0, 0, 972026941153538046, 1544730572491448254] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_11.v) T1_6 T2_11 L3 L4 L5 suffix0 = some suffix954 := by
  have h12 : allH [] run_root suffix954 = some suffix954 := rfl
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


end MUB6Joint.Seed0Native.Slab06_11
