import MUB6Joint.FirstArithmetic.Parts.Slab02_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_8.v).add v.v) T1_2 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 3398567417813669786, 4016759440787229058, 0, 3425765014965851594, 3201204939909550086, 3512112152846538394, 2661423877616435206, 0, 5, 3601713306714248102, 4610087906193830702, 5, 5, 0, 3029677067173933062, 3510981114117472262, 1, 2813824900408546086, 3435162778552242678, 1, 0, 3611322233215629650, 3436245506664739970, 17, 4142508343683091018, 0, 4160470309231995010, 4034881007321383038, 9, 2670034606466073938, 4609699811847931026, 3646667821198715426, 3502689522320991826, 3593826513331426954, 2598574820561577938, 4610288476452624522, 3908504794386853206, 3764750795881015658, 3475487742089254066, 3629124228414629482, 9, 3111307389067249562, 17, 3819049496122439578, 3139005685108967666, 4277880576073491038, 9, 4125294098252358778, 0, 2652267492219920390, 1, 2103179755030651590, 0, 2696357762457460742, 1, 2211028964807405574, 1, 3645860119971454982, 1, 4610985140365508798, 2462020648561790982, 2697453056870322182, 1, 2040129283315123070, 1553477238394249222, 4376296060441497606, 1, 4481079336703431142, 3494492561598660614, 1, 1, 1, 1, 3308987115806494726, 1, 1, 1, 2535525147124646054, 1, 3907657763910033414, 1, 3462834811384934590, 1, 1, 0, 1922551752539968454, 1481419505698222086, 2471638513602696250, 2075498312609263622, 9, 1877304443875922710, 17, 17, 2364158769495909818, 1823956303147806982, 17, 17, 9, 1, 9, 9, 2670016541834351706, 2319000280814612486, 17, 17, 2201387533507637254, 2436446120755548942, 1850652843276517382, 0, 5, 1706766933770113118, 17, 17, 3417072762424923898, 2885926243826511878, 2859782938760632258, 2121193699987980830, 17, 5, 5, 17, 17, 17, 4611331204611666230, 1, 3301135709982737498, 1, 17, 2372612324652007430, 0, 17, 17, 17, 17, 1859984535071326230, 3417148163229360134, 3336839514805456982, 1, 3557621296665591814, 1, 3148013322711474774, 1, 5, 2985128434008593294, 5, 3219623005747417638, 3620890889708590618, 0, 2787558357819463154, 2139207670631264646, 17, 17, 17, 17, 17, 1, 4323426805871420022, 3336382231309754374, 3462878725674229766, 3882099508495492162, 3382121159689256966, 0, 1, 0, 1, 1, 2372559093351604230, 1994485062202081286, 1, 0, 0, 3012131268443261066, 0, 2318762004559779250, 1778620681542430982, 17, 17, 0, 3854297168529772550, 5, 0, 0, 3398382751995401690, 2795199388522983430] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_8.v).add T3_1.v).add v.v) T1_2 T2_8 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_1.v).add T4_0.v).add v.v) T1_2 T2_8 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_0_3 : run_root_1_0 T5_3 suffix185 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_1_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.l T4_0.l T5_4.l suffix187 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.l T4_0.l T5_4.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_1_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.l T4_0.l T5_4.r suffix188 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.l T4_0.l T5_4.r ([0, 4149673391665553414, 1, 4610121580864049198, 3155099171415400454] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_1_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.l T4_0.r T5_4.l suffix193 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.l T4_0.r T5_4.l ([0, 0, 4609821783660558314, 4493167466043673314, 3683043466892343322, 3718346020098447554, 4232701958518196338, 3557390711855049050, 13, 3710039002795210290, 3890859393875330858] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_1_0_4_b3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l suffix205 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l ([0, 4608600292717314446, 1, 447, 3181989057370075142, 4400735489904365574, 4608792762198308114, 4131368102120124502, 4609048318555317394, 3744393465738477574, 463, 447, 4608094054858039686, 4609179241029461882, 471, 1, 4024354987717947710, 1, 1, 1, 4610455471885267382, 1, 4348085863985229830] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_1_0_4_b3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r suffix228 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4141299248444645382, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_1_0_4_b3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l suffix246 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l ([0, 3146733533456454890, 2741339851528860006, 9, 2354351254659920758, 3943218833350719002, 3335119415585796846, 3128533935957243682, 2840224893511922810, 3237389903548577450, 447, 2561779990130833306, 2219718005720069186, 4087746742248159274, 463, 3191948866089384074, 2903771769141720330, 3245716105674470358, 2912362288168038702, 9, 9, 3808155220182037722, 3362202740536111710, 9, 2966299406459990990, 3318191110403667186, 3003010141122457766, 9, 2516726942837625686, 4222925374306022874, 3610260861572084286, 3254889610357651218, 3038726075484992530] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_1_0_4_b3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r suffix279 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r ([0, 1, 1, 2074965762887381390, 1, 2866692905320312998, 1, 2524859060474344054, 1, 2701568575766159366, 1, 1823331471490806038, 1, 3597124438927818758, 1, 2453188253986058838, 2110765690355970126, 1, 1, 1, 1, 2695987084522418694, 1, 1, 1, 1, 1, 1, 2678280351675052502, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_1_0_4_b3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l ([4609056053290308070] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_1_0_4_b3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r suffix310 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r ([3460683464980287494] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_1_0_4_b3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l suffix311 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l ([0, 4446856036300535762, 3861371403571819634, 3718020924755146818, 3299072540864935314, 4347108608584971778, 3978666393007315298, 3735393372530013890, 4059889516548249930, 4338945567745815858, 3691236461035141538, 3502050521961723490, 4221306620236715858, 13, 3861678356235589570, 3789498789341950886, 9, 3344170285824734402, 3717502359748736474, 4167994006422156262, 3943561185051228202, 3511066869446473018, 3960872060225320570] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_1_0_4_b3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r suffix334 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r ([0, 3352500556294779390, 1, 2947730760322249590, 5, 3797784619600835438, 1, 3352579248400364682, 5, 3609345948792123814, 1, 3011027059217527694, 2623647749970588014, 4158063123992933246, 3545715210050334958, 3510336674368320722, 3091493821918212758, 1, 1, 3046871619180950246, 1, 3770983100071277254, 1, 3397720935120237534, 5, 3582500530326335782, 1, 3119140010247320294, 1, 4050258551224922798, 1, 3528465671052588038, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_1_0_4_b3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l suffix367 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l ([0, 4609566597244467290, 4186194143963844958, 4205592399915805018, 3926959498385113094, 4608502485392622714, 4150216596756564466, 471, 3371403018984494874, 3593164423956593774, 3174690977788991378, 4185717973824452618, 13, 3871354060717103290, 1, 4611057205987591538, 3674019609065570310, 4609724856864334302, 3792027053148349246, 4204796354370487794] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_1_0_4_b3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r suffix387 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r ([0, 1, 1, 3354519595717652486, 1, 1, 1, 471, 1, 2794925568159109854, 1, 2292215477277470726, 1, 3460665891544355882, 1, 3592228277488640598, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3781476501290205190, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_1_0_4_b3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l suffix414 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l ([0, 3238084047890713042, 463, 17, 17, 3664584299927390810, 463, 3228434424424016562, 2958632120718423754, 17, 17, 17, 13, 3282222535153543490, 17, 17, 3435934945878419178, 3057941166469738846, 17, 17, 3961962612281796690, 4241621204198224454, 3336371642542913706, 3138415947035849978, 17, 17, 3638165234778629818, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_1_0_4_b3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r suffix442 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r ([0, 463, 1, 1508703797000024606, 1220025404895023110, 3683624419351863302, 1, 2336898956329480766, 1868068100922773510, 1697854656553444238, 1193118106174840838, 17, 17, 2985882222095245862, 2066138241662812166, 2139206237931169058, 1436645714489208838, 1, 1, 17, 1, 3119667913741217798, 1, 2651808123085386158, 1, 17, 17, 17, 17, 3318779707456131078, 1, 17, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_1_0_4_b3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l ([3826265287320634642] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_1_0_4_b3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r ([3492876405915435014] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_1_0_4_b3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l suffix477 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l ([0, 13, 3879930250044213178, 13, 3443784772671109170, 13, 13, 13, 13, 4159294163993884098, 13, 3727643490146711138, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_1_0_4_b3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r suffix492 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r ([0, 4096041459910554006, 3001641930103246854, 3164606066071696382, 2587961605635436814, 4095302588364608818, 3896986442441683014, 3663678302850946522, 3208762788881101462, 3564986140272870866, 3110132156269137926, 3038834640878188162, 2534704711664136286, 13, 3861273738367701622, 13, 3326163418267513702, 3988113973542121646, 1, 3254616880949752590, 1, 4374648910228828982, 1, 3780886456852018282, 3289933384180036070, 3907426837242950486, 1, 3390282537094583346, 2822698056749674502, 13, 4158678482118488070, 13, 3501918401691906518] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_1_0_4_b3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l ([3853613975626428422] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_1_0_4_b3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r suffix526 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_1_0_4_b3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l suffix527 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l ([3818380678286798998] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_1_0_4_b3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_1_0_4_b3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_1_0_4_b3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_0_4_b3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l suffix530 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l ([3844640779054084830] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_1_0_4_b3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r suffix531 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r ([3371508492425719814] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_1_0_4_b3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l ([4106742671105048582] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_1_0_4_b3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r suffix533 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_1_0_4_b3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l suffix534 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l ([3765005213261697510] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_1_0_4_b3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r suffix535 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r ([2958070336499912710] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_1_0_4_b3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l suffix536 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_1_0_4_b3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r suffix536 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r ([3434558755171205126] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_1_0_4_b3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l suffix537 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l ([3628867764446663778] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_1_0_4_b3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r suffix538 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_2.l.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r ([3381091153267593222] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_1_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.l T4_0.r T5_4.r suffix204 = some suffix539 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.l T2_8.l T3_1.l T4_0.r T5_4.r suffix205 = some suffix539
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix525)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix367)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix309)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix228)
            · exact ok_root_1_0_4_b3_b0
            · exact ok_root_1_0_4_b3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_1_0_4_b3_b2
            · exact ok_root_1_0_4_b3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix311)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix310)
            · exact ok_root_1_0_4_b3_b4
            · exact ok_root_1_0_4_b3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_1_0_4_b3_b6
            · exact ok_root_1_0_4_b3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_1_0_4_b3_b8
            · exact ok_root_1_0_4_b3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
            · exact ok_root_1_0_4_b3_b10
            · exact ok_root_1_0_4_b3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
            · exact ok_root_1_0_4_b3_b12
            · exact ok_root_1_0_4_b3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix492)
            · exact ok_root_1_0_4_b3_b14
            · exact ok_root_1_0_4_b3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix527)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_1_0_4_b3_b16
            · exact ok_root_1_0_4_b3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix528)
            · exact ok_root_1_0_4_b3_b18
            · exact ok_root_1_0_4_b3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
            · exact ok_root_1_0_4_b3_b20
            · exact ok_root_1_0_4_b3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
            · exact ok_root_1_0_4_b3_b22
            · exact ok_root_1_0_4_b3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix536)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
            · exact ok_root_1_0_4_b3_b24
            · exact ok_root_1_0_4_b3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
            · exact ok_root_1_0_4_b3_b26
            · exact ok_root_1_0_4_b3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix536)
            · exact ok_root_1_0_4_b3_b28
            · exact ok_root_1_0_4_b3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix538)
            · exact ok_root_1_0_4_b3_b30
            · exact ok_root_1_0_4_b3_b31

theorem ok_root_1_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.r T4_0.l T5_4.l suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_1_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.r T4_0.l T5_4.r suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_1_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.r T4_0.r T5_4.l suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.l T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_1_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.r T4_0.r T5_4.r suffix539 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.l T3_1.r T4_0.r T5_4.r ([0, 3824726538213912958, 3600487170654869106, 3370663410902496078, 3663273684270183070, 13, 3281057053341758470, 3483570232516145654, 3520090880968839686] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_1_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.l T4_0.l T5_4.l suffix548 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_1_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.l T4_0.l T5_4.r suffix548 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.l T4_0.l T5_4.r ([3611786201025843206] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_1_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.l T4_0.r T5_4.l suffix549 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.l T4_0.r T5_4.l ([3291590374247622362] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_1_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.l T4_0.r T5_4.r suffix550 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.l T4_0.r T5_4.r ([0, 3584834524691191210, 2859676714123759622, 2967841374513874730, 2310342896615686830, 3281892683582259798, 13, 2840816995969704994, 2535434927013475482, 17, 13, 3864084226397209334, 3120437195465170950, 3373191814569116906, 2895810899076546670, 3565923062126215174, 13, 3210384843878724078, 17, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.r T4_0.l T5_4.l suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.r T4_0.l T5_4.r suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.r T4_0.r T5_4.l suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.l T2_8.r T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.r T4_0.r T5_4.r suffix570 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.l T2_8.r T3_1.r T4_0.r T5_4.r ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.l T4_0.l T5_4.l suffix573 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.l T4_0.l T5_4.r suffix573 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.l T4_0.r T5_4.l suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.l T4_0.r T5_4.l ([4107278724602086318] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_1_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.l T4_0.r T5_4.r suffix574 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.l T4_0.r T5_4.r ([3417428556377907206] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.r T4_0.l T5_4.l suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.r T4_0.l T5_4.r suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.r T4_0.r T5_4.l suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.l T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.r T4_0.r T5_4.r suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.l T3_1.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.l T4_0.l T5_4.l suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.l T4_0.l T5_4.r suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.l T4_0.r T5_4.l suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.l T4_0.r T5_4.r suffix575 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.l T4_0.r T5_4.r ([3373191927094100110] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.r T4_0.l T5_4.l suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.r T4_0.l T5_4.r suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.r T4_0.r T5_4.l suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_2.r T2_8.r T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.r T4_0.r T5_4.r suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_2.r T2_8.r T3_1.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_1.v).add T4_0.v).add T5_4.v) T1_2 T2_8 T3_1 T4_0 T5_4 suffix186 = some suffix576 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_8 T3_1 T4_0 T5_4 suffix187 = some suffix576
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix539)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix193)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix188)
            · exact ok_root_1_0_4_b0
            · exact ok_root_1_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
            · exact ok_root_1_0_4_b2
            · exact ok_root_1_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix539)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix539)
            · exact ok_root_1_0_4_b4
            · exact ok_root_1_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix539)
            · exact ok_root_1_0_4_b6
            · exact ok_root_1_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
            · exact ok_root_1_0_4_b8
            · exact ok_root_1_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
            · exact ok_root_1_0_4_b10
            · exact ok_root_1_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
            · exact ok_root_1_0_4_b12
            · exact ok_root_1_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
            · exact ok_root_1_0_4_b14
            · exact ok_root_1_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
            · exact ok_root_1_0_4_b16
            · exact ok_root_1_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix574)
            · exact ok_root_1_0_4_b18
            · exact ok_root_1_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
            · exact ok_root_1_0_4_b20
            · exact ok_root_1_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
            · exact ok_root_1_0_4_b22
            · exact ok_root_1_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix576)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
            · exact ok_root_1_0_4_b24
            · exact ok_root_1_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
            · exact ok_root_1_0_4_b26
            · exact ok_root_1_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix576)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix576)
            · exact ok_root_1_0_4_b28
            · exact ok_root_1_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix576)
            · exact ok_root_1_0_4_b30
            · exact ok_root_1_0_4_b31

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix576 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([0, 1, 0, 1, 1, 1, 2713605205168762886, 1, 1, 2092953165349486598, 1, 1, 2551915045738434566, 1, 1, 1, 1, 1, 0, 1, 3037380077961605390, 1, 3226073466184659702, 3190414234856394758, 3037792794782461990, 1, 3262418252956955286, 1, 1, 1, 2543409413580972038, 0, 2156175033550741510, 1, 1724356899453116422, 1, 2633076408270004230, 9, 2345377709920616454, 1, 1940441704361226798, 17, 9, 2075750418354487782, 1597938978880159750, 1, 1, 1, 2687563689429577734, 17, 2580250487658463238, 1, 1930832083440902150, 2633444705407758542, 2236874041131700230, 1, 1, 2660735902047395846, 2786739045709107206] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_08
