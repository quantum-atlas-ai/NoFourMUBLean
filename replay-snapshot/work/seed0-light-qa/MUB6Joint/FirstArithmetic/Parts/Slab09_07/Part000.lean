import MUB6Joint.FirstArithmetic.Parts.Slab09_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_7.v).add v.v) T1_9 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1666362656757030014, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1424370706262522578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4608788682729358394, 4609214392782545054, 0, 0, 21, 4335585587704690982] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix9 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([8124482068229614, 621342823242813166, 4041364946295523058, 0, 13, 21, 13, 3772010985903187514, 13, 0, 0, 0, 13, 1595435886688861678, 13, 0, 3065623143132710698, 21, 0, 13, 21, 21, 13, 13, 13, 13, 13, 13, 3619389975798900482, 3327469637700918090, 13, 13, 0, 0, 0, 13, 1444982585857289042, 13, 1985652034588535418, 2624538660059998322, 1794496216804937726, 0, 13, 13, 13, 3075206484597075062, 13, 2335661770895019086, 13, 2336677718602387254, 3074854641886350454, 1472673698168098542, 2526497406021103166, 0, 2858389890424916778, 2989920214438104830, 936693308831444494, 1896012565886119438] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix67 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1787924772517772606, 3511543677875671046, 0, 8880109119344246, 6370864630025294, 7188308776569902, 7956751683292646, 0, 3145817123593562370, 0, 0, 1396758209219805182, 0, 0, 13, 13, 3673450763672066274, 2958394645668699606, 13, 0, 0, 1379774295988961278, 0, 1114983962300043158, 13, 2363382658161934214, 1526716328240349070, 0, 0, 3790652634466095574, 2355380492381166910] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix98 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2993250810655151794, 0, 3145845536071259086, 3361798673557934430, 3181927161187930998, 3361974646958010486, 3609601939891163854, 3254143419907805454, 3200197041532244046, 3483932424910410558, 3565217026291011982, 0, 1, 4032404189799591942, 1, 3951990547673329670, 3933431099905245190, 3583029440358043654, 0, 0, 0, 6186550512577266, 0, 3591288809226645926, 0, 3931650178349401202] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add v.v) T1_9 T2_7 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_7 T3_9 T4_0 v

theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix125 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([0, 2866437263264183538, 3100343260968821494, 2866463557054010642, 3028435123202941598, 9, 2802920632601846866, 9, 2686002783762138202, 3370637973951247450, 3325839094232253466, 3136274343187088810, 3037476145325573578, 2614596607412802818, 0, 9, 1, 9, 9, 9, 3271339962154791798, 3064446826251113578, 3163411814873125614, 9, 9, 9, 9, 9, 9, 2704238252827087838, 2596547033121232106, 0, 9, 9, 2992485911927165958, 1, 9, 2893213180309230398, 2803343386232349326, 2551317917937890522, 2578313299222008622, 2443433940100190814, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2074067551508334114, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1975032975826608998, 9, 0, 3379610813466956798, 3325198130492052810, 3091380059358197250, 3217313886366127306, 3474080337129338378, 2965490839880570114, 0, 3298721804595975006, 3010464627848410538, 3127444023569798210, 3064648466376381350, 3433802692173436314, 2848616997275898962, 2713825470235333494, 3109992574811641354, 0, 9, 9, 9, 9, 3307279707322029802, 9, 9, 2641099519156508146, 9, 9, 2965446335429375834, 2578004499663173746, 0, 9, 2911147804096267578, 2803360119425164482, 9, 13, 3235503163059320490, 2470226409948910946, 2227436341112591546, 9, 1560938325367899730, 2830689803782346506, 2633199145858987738, 2353228618882947186, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_9_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_4.l suffix236 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_4.l ([3460165399005929606] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_9_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_4.r suffix237 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.l T4_0.l T5_4.r ([3689290788461617158] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_9_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_4.l suffix238 = some suffix239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_4.l ([3271418766023155718] ++ tail) = some tail from by
      intro tail
      rfl) suffix239
  | decide +kernel

theorem ok_root_9_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_4.r suffix239 = some suffix239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix239
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_4.l suffix239 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_4.l ([3180647278115127894] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_4.r suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_4.l suffix240 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_4.l ([2964892121441493430] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_4.r suffix241 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.l T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_9_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_4.l suffix241 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_4.l ([0, 21, 21, 3608313509832590342, 3743087436097741526, 3518474450541667190, 3689307977331229190, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_4.r suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_4.r ([4418152597196455942] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_9_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_4.l suffix252 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_4.l ([0, 1, 3473666955118232278, 3689554096137396446, 3491944935770948062, 1, 3824929592701076506, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_4.r suffix260 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_4.r ([0, 1, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_4.l suffix263 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_4.l ([0, 9, 17, 3423700722935841890, 3580992690287493910, 9, 17, 3752137945802434066, 17, 3689359894895699370, 3905084342553633906, 3581070880167020210, 3778728174232143274] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_4.r suffix276 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_4.r ([3877605871469110190] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_4.l suffix277 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_4.l ([0, 3351893559851213798, 3545227535541281318, 3334151436498830126, 3581541810446966934, 3198608152742216954, 3378382976808330110, 3698634906836485450, 4013407721316369302, 4428019206665896398, 3824027447706559786, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_4.r suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_4.r ([4301225041547165702] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_4.l suffix290 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_4.l ([0, 1, 1, 1, 3234915358130262726, 3369772812919423302, 3109043181083271710, 1, 2956079449844085462, 2803194488305824246, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_4.r suffix301 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_4.r ([3262244887224786950] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_9_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_4.l suffix302 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_4.l ([0, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_4.r suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_4.l suffix310 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_4.l ([0, 9, 9, 3027573819051778398, 9, 9, 2433758452524376838, 2568664345954738430, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_4.r suffix320 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_4.r ([2973627457613201414] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_9_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_4.l suffix321 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_4.l ([0, 9, 2739835714871517782, 1, 2559999455593808190, 1, 9, 2532318357011734918, 9, 2217875872761094670, 1, 1885031652671578246, 1, 9, 1695229755007361246, 1105917481301795326, 1173445430578274310] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_9_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_4.r suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_4.r ([2506000643586924550] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_9_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_4.l suffix339 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_4.l ([0, 3617879681900352278, 3761695983202472318, 3528036276102566454, 1, 3464537220445778942, 3608340327608341126, 3361200573592187710, 3536559716011524454, 21, 21, 3725745801264362842, 3905489796055258118, 3689971859015021730, 3941786684933042894, 3388856014039224854, 1, 3235276135382283314, 3388108449212043894, 3100440722365870910, 3271340279982731510, 5, 3816618950846845446, 5, 3653829520131101786, 3343740431778190642, 3744226933869679238] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_9_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_4.r suffix366 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_4.r ([0, 3770083075079659806, 3644369236137746438, 21, 4094148639714161310, 4274494849049411726, 4229124858503372806, 3271155690493067270, 3941545642777981534, 3995997908012486662, 3788608131493789702] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_9_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_4.l suffix377 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_4.l ([0, 1, 1, 3289415495229407830, 3464845049258803206, 3244739889661837534, 1, 3951743621715505718, 21, 0, 3671530532166686258, 3707418711956600138, 3797578416326321362, 3617773759416939690, 1, 3545698255365346882, 3572605649949398314, 3590892357975258610, 3653819770665178226, 3923868424970991298, 4203267051282085522, 0, 21, 21, 3878458646284682078, 21, 21, 21, 1, 1, 3608489491822416846, 3644351360642826782, 3734735253715165798, 1, 21, 21, 4464247268690334850, 21, 3934088707674595822, 3888938958236745734, 1, 1, 2965658077317673470, 3028594388844634118, 2786032915640709126, 1, 3835178655257317382, 3407230399418471358, 0, 1, 1, 1, 3370234539082699606, 1, 3415648818896138502, 1, 21, 21, 3744094476944020858, 3960038887191180038, 4032878749031601218, 4231020064151400454, 1, 2920499579793183582, 1, 2660082857640202382, 1, 3064746227657610810, 3163834662338434014, 2930456352281073018, 3012239053350244358, 3584088391043608670, 3227948490040229894] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_9_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_4.r suffix450 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_4.r ([0, 1, 3996014692116889606, 3833709475112968198, 1, 1, 0, 1, 1, 1, 1, 21, 4031885787213402118, 1, 1, 1, 1, 1, 1, 3226876935347163142, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_9_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_4.l suffix476 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_4.l ([0, 9, 3441460696172454798, 3153841261938598970, 3324666026994909846, 9, 17, 9, 3054221136186057694, 3563374081603122754, 3734080099403609362, 3482586056003245498, 0, 3634965585790543234, 3634824951381624010, 3662048627357033770, 3679904816451454026, 3616836734992704970, 17, 3643910954696377738, 3643752753871234226, 21, 21, 21, 21, 3814942092930614994, 3823773481994266162, 3887034639412537018, 3904855652724794866, 3509102488303998322, 3499954671820219546, 3518188757906781442, 3518030574261552110, 3472941638220723650, 3472801020991685874, 3473011886705952098, 3472853703060726882, 3716223858769458842, 3725064052516099538, 3797350044324755042, 3824178282661590362, 3689070190761080546, 3697910384507713058, 3752173147354158786, 3769985390343226834, 9, 3526624013546964538, 3234681033304819434, 3441354327012738466, 2919821688118449458, 3072627622259053470, 2739976624157733986, 2883819408228205142, 9, 9, 9, 2388220941509870558, 3244089459813136058, 3414835068622165338, 3109315473418974746, 0, 3333743818331092338, 3315597615865500786, 3306840933463028962, 3288690375900640142, 3279568561148433858, 3261413562589811922, 3234638049271641418, 3207467098314982410, 3554393588454577850, 3563251391567140306, 3608555419569698418, 3626398483244102962, 3509216717253793538, 3509058525018600994, 3536343704925591266, 3536150371268040114, 3090888371501888906, 3054754184575693922, 2992011541378888922, 2946870232507421502, 3009682711872091610, 2973530932759852226, 2883766657439126858, 2820593349282206662, 5, 3297939553561613802, 3163262332486817498, 3253141103280395586, 3252885655880996666, 3243724688240907834, 3181039099322570522, 3180854630544569770, 9, 3027261385949869746, 2649763258466809730, 0, 9, 3189215119394587946, 3144425164617303482, 3108229422219863178, 9, 9, 9, 9, 3459536237835712338, 3450362058842691194, 3459623992607618898, 3450414663602300474, 9, 9, 3360386264972928978, 3342160957799728834, 9, 2865299285909263642, 2739501772573431234, 2667303672975746122, 9, 9, 9, 2486996788361651418, 3171657988872329098, 3144478224642733714, 3081766187382888338, 2435, 9, 9, 2919469260282124322, 2435] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_9_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_4.r suffix605 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_4.r ([0, 17, 3517916456981201102, 3251948794700489286, 3913714160211624926, 3985965087907742294, 3940656704397640150, 17, 3670440125845701666, 17, 3243390788894482926, 3063603054140555270, 2558957822945493438, 3598981559510356950, 3787534901559140966, 0, 3297442625896846182, 3270254048394420798, 3270509057782546950, 3243294169310576718, 3234242577273390030, 3207053991181025982, 3171262577004446374, 3135040480687792406, 3554068416481137866, 3553866260960777142, 3644193194176762806, 3661952746507223542, 3499866753839568178, 3481658987312800810, 3535930675101279322, 3535667015649354446, 3009586418705675038, 13, 2883688166912266582, 2748527547335999494, 2919360365681603470, 2865167808370836030, 2739379280106627582, 2649144830404976646, 3297768227366761650, 3270570905310950230, 3279960734611821374, 3243707993703583966, 3207528945843459354, 3171315619849950174, 2435, 2455, 0, 1, 3026857478477627398, 3544621730403566222, 3661645149514817542, 17, 3526343406154449166, 3332671158522265702, 2487120753517027334, 13, 3018528089200664582, 3126059910229648014, 2946048188493864966, 2711984118310486022, 3215876300683257178, 17, 0, 3162035329395205170, 17, 3072024900909318974, 3026786800654942670, 17, 2954764030211687374, 2900518730702553718, 3432163088408905106, 3413946525789111458, 3432171772833047794, 3413893706281689990, 3359955831940818418, 17, 3314893275589682570, 3278627198791115842, 2820122715356283894, 2765921361952481982, 2586076401070695078, 2486812753308590278, 9, 2639662113862935358, 2396749123062334286, 2297467878819193230, 3108282473655350658, 3063053143724131418, 2435, 2435, 2991021611547698666, 2945792281616475346, 2435, 2435, 0, 17, 17, 3314656382239900254, 17, 17, 2360720845441490950, 2189232164550950918, 3008790234849092382, 2792582564716568726, 2603475437731086342, 17, 2585196817539334566, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_9_0_4_b30_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.l suffix716 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.l ([0, 9, 9, 9, 1, 9, 9, 9, 9, 9, 3459659340188992658, 3450862937929082154, 3464250728948098058, 9, 9, 13, 3432602214455698570, 9, 3045649747262235446, 9, 1, 9, 9, 9, 9, 3279880487443387754, 3270767889691452490, 3243992273294120186, 3234879701312045966, 9, 9, 9, 3153673964372845586] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_9_0_4_b30_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.r suffix749 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.r ([0, 1, 1, 1, 9, 1, 1, 3459536332325897094, 1, 1, 1, 3432382664317477886, 3423226077510533862, 3432444047990375238, 1, 1, 1, 1, 9, 1, 1, 1, 3261650911072928510, 1, 1, 1, 3189452424928019326, 3162281491151274510, 3117509051250754126, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_9_0_4_b30_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.l suffix779 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.l ([2911341146344809030] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_9_0_4_b30_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.r suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.r ([2983293590583009286] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_9_0_4_b30_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.l suffix781 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_9_0_4_b30_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.r suffix799 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.r ([2874411136338510534] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_9_0_4_b30_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.l suffix800 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.l ([2469882335825519614] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_9_0_4_b30_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.r suffix801 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.r ([2559681937252913238] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_9_0_4_b30_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.l suffix802 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.l ([0, 13, 3689281013526144434, 3770424679598458210, 13, 3671143306505774626, 13, 13, 13, 3518562145183274658, 3536440341690103194, 3554731379043030650, 3599626792447513882, 3473407204085495570, 3491272215042729490, 13, 3536422182568887754, 13, 3887694277669050178, 4149038807088019298, 13, 3842508515885995970, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_9_0_4_b30_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.r suffix825 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.r ([0, 3725151618309924018, 3751988644149871510, 3833281706364388362, 3905101969099899486, 3688990716687041842, 3706811755769152546, 3788087157078205618, 3841884233801138990, 21, 21, 4355540224795215338, 21, 4022151072139577002, 4075948114502665642, 13, 4454100283901052202, 3554296582324175962, 3572135247952143062, 2443, 3716303049377931422, 3500103664236020962, 3499910339168461694, 2439, 3589982048248701350, 3959549707596641810, 4040359603170591898, 4355936212189529490, 4607777344740639454, 3896331955118065322, 3950111448244856146, 4265643905000122018, 4490366626971173930] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_9_0_4_b30_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.l suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.l ([3573641548817810458] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_9_0_4_b30_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.r suffix859 = some suffix860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.r ([3987779440429973510] ++ tail) = some tail from by
      intro tail
      rfl) suffix860
  | decide +kernel

theorem ok_root_9_0_4_b30_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.l suffix860 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.l ([3144973438668113586] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_9_0_4_b30_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.r suffix861 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.r ([0, 3652821018971153834, 3661634858798515370, 3742901382410224994, 3769659273477858294, 9, 3616457970417820986, 3679446315783906506, 13, 4030771191762249274, 4237892128302655026, 3904626288494716634, 13, 3432399938675844466, 3423181830757426202, 3459456239776359650, 3450141434964509358, 9, 3323935315619620042, 3324145584333858258, 3278775589929022398, 3833114185459648330, 3859854497226106378, 4166326737650501570, 4309949473350141330, 3751882004406863858, 3760599130160752322, 13, 3895653268397823786] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_9_0_4_b30_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_9_0_4_b30_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.l T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.r ([3001341295927407842] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_9_0_4_b30_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.l suffix892 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.l ([0, 9, 2748737945124958926, 9, 1, 9, 9, 9, 9, 3028004647219967330, 2991896874342634514, 2920138063999481042, 2857043955039507182, 9, 2892685586526573706, 9, 2439, 9, 2352834972245217918, 2182014699724878630, 1, 9, 9, 9, 1641574201751240998, 2695134451167450482, 2605045124132303846, 2443311138394436786, 2245232331944555070, 9, 2424777830526710882, 2182031785104676178, 1929883386257421030] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_9_0_4_b30_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.r suffix925 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.l T5_4.l.r ([0, 1, 1, 1, 2550377345871012254, 1, 1, 1, 2946773149067281006, 1, 1, 1, 2829529861965767414, 2757340584230985998, 2559577801474425086, 1, 1, 1, 1, 2010412043078025446, 1, 1, 1, 2496923853646377430, 1, 1, 1, 2298615777547227758, 2136416161495482374, 1632699038180065286, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_9_0_4_b30_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.l suffix956 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.l ([0, 1, 1, 9, 1, 2731364948441347038, 2560307731165962382, 1, 2479101435880613018, 2199931413499633982, 1106836130570530822, 1, 9, 1, 17, 1471585382881591302, 1255310582887379978, 584648759088734214, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_9_0_4_b30_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.r suffix975 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.l T4_0.r.r T5_4.l.r ([0, 1, 1, 1, 1, 1956816627134332934, 1, 1, 1, 1, 1, 818506192529350662, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_9_0_4_b30_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.l suffix990 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1470445606413861798, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_9_0_4_b30_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.r suffix1018 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.l T5_4.l.r ([0, 9, 2288935591278198862, 9, 1, 9, 9, 2685269366556640134, 2595048098126332342, 2298192834938978750, 2118057980584558598, 9, 9, 9, 1739451940711313414, 9, 1650000987498356742, 1069581975979114502, 1, 21, 21, 2046273289127789318, 1866015311306514598, 1006601812870012934, 1159715446177153030, 9, 1541588827685257574, 9, 466055460327739398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_9_0_4_b30_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.l suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.l ([1115293248880157574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_9_0_4_b30_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.r suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.l T3_9.r.r T4_0.r.r T5_4.l.r ([908163442470662150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_9_0_4_b30_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.l suffix1049 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.l ([0, 3289230699965601482, 3289125327238206866, 3271479935138739866, 2439, 3217049754467186498, 3198912391044290074, 3154262881697535834, 2439, 3473992272884799610, 3626947646284896130, 3546383680270244106, 3789498929813395402, 3563861629110098194, 3590725051818965018, 13, 2439, 2866367658679342898, 2866323936088430026, 2686619403180578586, 2596697322331051250, 2803193955619968914, 2749071835881690674, 2533479140464531394, 2439, 5, 3019577869207607274, 2867079815142316106, 2983469520930216258, 3010429700762769530, 2821884905296763474, 2439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_9_0_4_b30_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.r suffix1081 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.l T5_4.l.r ([0, 2443, 2443, 2439, 2443, 2435, 2435, 2439, 2439, 2443, 2443, 2443, 2443, 2435, 2435, 2439, 2443, 2839232339115127710, 2731076004516286686, 2439, 2443, 2435, 2435, 2439, 2439, 2443, 2443, 2443, 2443, 2435, 2435, 2439, 2443] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_9_0_4_b30_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.l suffix1114 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.l ([0, 3226997560149587546, 3218184106870117062, 17, 3019787313926141890, 2866840874226664522, 1571479198956893698, 3934870648371247354, 3182408870229805674, 17, 17, 954760787502826802, 17, 17, 1850975939514747826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_9_0_4_b30_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.r suffix1129 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.l T4_0.r.r T5_4.l.r ([0, 3125402370450784262, 1, 1, 1, 2439, 2439, 1543772944256201874, 1, 3760501756763247290, 2443, 2310175742165170058, 1, 2439, 2443, 1940519683849451906, 1831976836704237442, 1337400904996691974, 1, 17, 1, 2439, 2439, 486386689891980650, 1, 2873293510576350194, 2443, 17, 2439, 2443, 17, 1246931801784014810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_9_0_4_b30_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.l suffix1161 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.l ([0, 9, 3081669035223348906, 9, 2439, 9, 9, 13, 9, 13, 3491487221105129674, 3644960219501263498, 3369726964143184274, 13, 9, 2541774079699449562, 2200194737942829290, 585375966240982766, 9, 9, 9, 1132858943565473938, 2947326048527718946, 2965199830009256290, 2668823399370857534, 2470928744055839774, 2730845111369226866, 1885345790093774326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_9_0_4_b30_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.r suffix1189 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.l T5_4.l.r ([0, 2435, 2435, 2439, 2439, 9, 987164831024424638, 853418991081178906, 2180399061880508846, 2435, 2435, 2439, 2443, 2447, 2435, 2447, 2447, 2435, 2435, 2439, 2439, 2447, 2435, 2439, 2447, 2435, 2435, 2439, 2435, 2435, 2435, 2447, 2435] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_9_0_4_b30_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.l suffix1222 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.l ([0, 13, 2236257125282793242, 13, 13, 13, 576456662744792034, 117090474500081690, 252198598894917986, 8458385854167626, 1265507291719970254, 17, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_9_0_4_b30_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.r suffix1235 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_7.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_9.r.r T2_7.r.r T3_9.r.r T4_0.r.r T5_4.l.r ([0, 2439, 1682886825263231294, 1372358909636900602, 1417201941540238802, 1497588367544547050, 1524558017293448554, 1255115682635315314, 1300011430988216114, 2439, 2451, 13, 1669640404644919490, 13, 1885100218769209610, 1534400371458308514, 2439, 612174263217627142, 431956114116966258, 710792615217329706, 62264846577563530, 521214735224403410, 476675245000882378, 665580482410313594, 2439, 2439, 1044383532106496618, 1071176843769190626, 1017202194810296366, 2439, 873123411985783610, 908967903368272330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_07
