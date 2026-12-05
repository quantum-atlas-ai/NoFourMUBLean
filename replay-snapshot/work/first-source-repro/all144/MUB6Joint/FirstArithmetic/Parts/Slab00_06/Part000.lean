import MUB6Joint.FirstArithmetic.Parts.Slab00_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_6.v).add v.v) T1_0 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 1604143035854159870, 1306949320804925438, 1, 690699183514796030, 17, 1, 0, 1, 7339051889749942, 3353565577741852598, 2957903039081487702, 1265059726145626110, 8301150476717750, 0, 4609664154188898294, 4304443253240897470, 3462674838399753782, 2345764083896999574, 684085355046825886, 8001491703499942, 0, 0, 0, 1489640350298917754, 0, 0, 2750160063001127058, 0, 4341070210983010310, 4465883116789399558, 2332872542517968366, 0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix36 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 3573245671620994930, 0, 0, 4501068124441354246, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix44 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3688453238001564274, 3404727264845220338, 3461045416339932714, 3707685157079034266, 4084839635874085322, 4607723960701585434, 4607856962643608666, 4607197161797805850, 3626552891625084434] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix53 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3698785703148812242, 4526335406127339426, 3762496809930310730, 3181901825186735658, 0, 9, 0, 3224583579769518530, 3751504590176254298, 3913634091255966146, 17, 3787534082162587562, 3234889532502620138, 2875173265409484882] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix67 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3636017135529129914, 3335217743743763610, 4273315648607221010, 0, 9, 3772198806044205918, 0, 9, 4133572441063211014, 4395510135513219638, 0, 0, 4610201042434147142, 4268415603253608454, 4611224280865595982, 0, 0, 3198495122098043346, 0, 0, 3244213313796675410, 3770540467632240602] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_5.v).add v.v) T1_0 T2_6 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix89 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix89 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([2603077892784547478, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix91 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([0, 0, 3755831190593028102] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix94 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix94 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_5.v).add T4_5.v).add v.v) T1_0 T2_6 T3_5 T4_5 v

theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix96 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix96 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_5_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.l T4_5.l T5_2.l suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_5_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.l T4_5.l T5_2.r suffix98 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.l T4_5.l T5_2.r ([0, 1677599664136662302] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_5_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.l T4_5.r T5_2.l suffix100 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.l T4_5.r T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_5_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.l T4_5.r T5_2.r suffix101 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.l T4_5.r T5_2.r ([0, 3117058544629710406, 3715475886753651394, 0, 13, 13, 13, 2839211707995658914, 13, 13, 0, 13, 2478800591593480190, 3734385695305506662, 3441546879332360190, 1975030753086438582, 1695666838541754022, 159, 159, 13, 13, 3388422634864638906, 13, 1975312227602332482, 2803631511150999810, 2686362187642960482, 3896915873187815422, 3644644509468078078, 13, 2326162006864523262, 3379414963799863182, 3136071728886247422, 3582218396654484718, 13, 13, 3325873144945319238, 0, 4607451675081038538, 4067872263519598122, 4445471133352851506, 4607224364938761474, 3600276725411345762, 4356126042302181990, 4608084538570210374, 13, 0, 4517116319190367342, 4183850453562297686, 17, 17, 159, 159, 4309952025940674314, 4012714751097686186, 4167018231866849450, 4040772723201038770, 17, 3663072290855188082, 159, 4607919015002608422, 4607585244168344738, 4157479654785576518, 4607742048943730286, 4400357151984701438, 4607479571017968234, 4607216083129101298, 3924053026971671362, 4329595895033895434, 4023228597840198402, 21, 4518031911493318834, 2686309222672390538, 3780121334634247426, 3590883129075693018, 3037361294935781094, 4607900408649387446, 4095725863385454826] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

theorem ok_root_5_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.r T4_5.l T5_2.l suffix178 = some suffix179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.r T4_5.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix179
  | decide +kernel

theorem ok_root_5_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.r T4_5.l T5_2.r suffix179 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.r T4_5.l T5_2.r ([0, 13, 1142119909735083190, 1345089756654201498, 467090139573939294, 13, 1759244999677095230, 13, 1309272065544350966] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_5_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.r T4_5.r T5_2.l suffix188 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_5.r T4_5.r T5_2.l ([0, 13, 3600047368204764062, 2299703344385730242, 3218191970956615902, 3628282826821493826] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_5_5_2_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.l suffix195 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.l ([0, 13, 13, 159, 1070678042548635866, 1678514458880726290, 163, 13, 1687763550161376346, 159, 13, 13, 163, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_5_5_2_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.r suffix209 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.r ([0, 1317936216778042242, 863011081762442598, 159, 159, 575326064153872962, 7846226014284786, 159, 159, 13, 1345195308567910946, 2083583337250420514, 159, 1097853571509204978, 656562380711655674, 1291517151764092178, 167, 1885310604460723462, 1615033054049808110, 159, 159, 1273225676121771002, 836385308393254366, 159, 159, 1894528909512334266, 2614902539551005138, 159, 13, 1309421598438992570, 1966859183071492138, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_5_5_2_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.l suffix241 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.l ([0, 3424547762299990542, 159, 3950701145692147718, 4355278045535399942, 2380557650106814470, 163, 2965297015584186374, 4292899380914065562, 13, 3046887988547023518, 3672194677932240902, 2507071734893260806, 2326927878706171910, 2866622271755227142, 3825456046058780498, 159, 4608291953172215366, 3056105771108353014, 163, 3969379323133804550, 163, 3699918205783717378, 4608819773113619070, 13, 2957492771444306718, 3699796500209233926] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_5_5_2_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.r suffix268 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.r ([0, 159, 159, 159, 159, 159, 159, 163, 171, 159, 159, 171, 171, 163, 167, 171, 167, 159, 159, 159, 159, 159, 159, 163, 159, 159, 159, 175, 159, 163, 159, 171, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_5_5_2_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.l suffix301 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.l ([0, 13, 386601490877884274, 9, 791644618195690666, 9, 1008282957191246374, 13, 13, 1165583488848652114, 395854980862543898, 9, 845934164457670074, 13, 981507650148442982] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_5_5_2_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.r suffix316 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.r ([0, 8229036935751866, 7921697380559298, 458242275695289914, 70774708779247578, 8220825016723314, 7966111737825402, 9, 106927054827251354, 467771836775634610, 8422413057447858, 359966921282990750, 8484303938942058, 8343841076324042, 278797356658147950, 8405787775460334, 566622330267192026, 8220042988473502, 163, 163, 35505721539643746, 8185554568653402, 566596990538368826, 242206198094612674, 13, 656791079297444274, 1237808207941707346, 167, 17, 8659873384900738, 405266843396867114, 8836104902256074] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_5_2_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.l suffix348 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.l ([0, 9, 1480155376419897694, 9, 9, 9, 9, 1768737123142340614, 2362571095035076614, 9, 2183102713727295774, 163, 2884751020282585094, 4289288408634048750, 9, 1444504768450527966, 9, 9, 13, 2129521046115872774, 2795030681903382534, 1571137012674256902, 2272868426955751430] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_5_5_2_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.r suffix371 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.r ([0, 163, 163, 2046748381104742406, 171, 9, 700998332685165650, 9, 1344547676742705606, 1381484910408142854, 167, 2218394592102416390, 167, 1025885610263035910, 557529099101733022, 1, 1561133290551951366, 163, 163, 163, 163, 1192162829786104978, 917276478936020554, 1930208824519463286, 1695828503511397222, 163, 163, 163, 163, 1125439185699086422, 738006871874494998, 2092742317682294790, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_5_5_2_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.l suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_5_5_2_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.r suffix405 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.r ([2083521764766717946] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_5_5_2_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.l suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.l ([3735999780795265118] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_5_5_2_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.r suffix407 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.r ([0, 2867034591871365846, 2758842887998272382, 3474528806323056646, 3492367591941337174, 2300091144253468774, 2083865825973891326, 2785847646008807430, 2713711118952886278, 5, 5, 2309107388247961910, 2741022712649125894, 3425524470121493810, 3425410369642821146, 4177063589653246526, 4338991217799852782, 2858660058579858078, 2732515511609848686, 3493035476904521734, 167, 3209484015757161666, 3763058042443133558, 2741531730195247854, 3344662996541501462] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_5_5_2_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.l suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.l ([2128997566584243578] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_5_5_2_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.r suffix433 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.r ([1390781061577905626] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_5_5_2_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.l suffix434 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.l ([2966527356122685446] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_5_5_2_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.r suffix435 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.r ([0, 1795903821557796870, 1462699159264489478, 1, 2191592724391546886, 1098039831905284102, 1, 1832011791551229958, 1, 2138660297634541574, 1796597892266242054, 2732217669459767302, 167, 1607253718471995398, 1193116187193667590, 1, 2074903634342739974, 2174575062651236542, 2687331154800373766, 1661323310353977350, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_5_5_2_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.l suffix456 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.l ([0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_5_5_2_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.r suffix460 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.l T5_2.r.r ([0, 13, 2191423471456808958, 3082775523158568878, 2884433082941599742, 13, 1525312905499529006, 163, 179, 13, 13, 3038108962226343342, 13, 13, 167, 13, 3154675620380397566, 13, 2056623363414765566, 2822041734238228414, 2668691301206405118, 13, 13, 2795275222627167742] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_5_5_2_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.l suffix484 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.l ([0, 4581761715014118902, 13, 163, 183, 13, 13, 4609514239478059838, 4033096617284931118] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_5_5_2_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.r suffix493 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_5.r.r T5_2.r.r ([0, 4428367387281944574, 3905897840044945406, 4607998360217586594, 4607726119185272174, 163, 159, 175, 159, 4375238246241934250, 4050759952387329206, 21, 4581517480952277498, 175, 159, 175, 159, 4185507507920867326, 3888182525693448190, 4608095271238373126, 3906750232679948286, 3528263897646440446, 4608530335092448518, 4608271365500559134, 3969765751176662462, 3880414033956203582, 4186535782852366166, 21, 4609057807811685234] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_5_5_2_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.l suffix522 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.l ([0, 13, 13, 1831878738407418370, 13, 13, 1098407726647060514, 13, 13, 13, 1715101807712447090] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_5_5_2_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.r suffix533 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.l T5_2.r.r ([0, 1219450761639709774, 791679165863104070, 163, 179, 548880610850548562, 8527915076783398, 765053788469836290, 404634289201273850, 13, 1264592310568921906, 1850060262127143154, 167, 17, 17, 1175039288352663370, 630332432043665618, 13, 1435535582386573150, 2147020760593583710, 1975708499418267646, 1161141461242473622, 737935037798801054, 1355016147913235686, 1026174588234506046, 13, 13, 2147192283787652262, 17, 1742211365858109842, 1427135313827441482] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_5_5_2_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.l suffix564 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.l ([0, 2759475126354429266, 163, 3961189783104774150, 4609418520286343294, 2021347064173822718, 1796044452898366714, 2777244991395282950, 2696127945823187190, 2696719399954162858, 3700517380765163526, 1949860734760870286, 2696487845964726278, 13, 3272735949482605474, 4609391726615205954, 2507726546296800850, 2381960008742181010, 3800005403560636534, 3425763414817903778, 13, 4610331743954985982, 2471873670430139858, 3647392887946878982] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_5_5_2_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.r suffix588 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_5.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 3120990203260682826, 163, 4038784157102415878, 163, 179, 179, 183, 179, 2192150254936136362, 179, 4465892021176898942, 183, 4326846542613129098, 179, 183, 179, 2328048753507288922, 179, 4116286510964543542, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_5_5_2_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.l suffix621 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_5_5_2_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.r suffix621 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.l T5_2.r.r ([2642126447689091634] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_5_5_2_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.l suffix622 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.l ([3862390840666998170] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_5_5_2_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.r suffix623 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_5.r.r T5_2.r.r ([0, 13, 3835185055491750194, 4239964742224156450, 13, 3435067844159272746, 4610076991037575606, 175, 4060260286903047490, 13, 3970724542866780750, 3826713885418887826, 4330476204414789674] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_5_5_2_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.l suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_5_5_2_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.r suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.l T5_2.r.r ([2192342629791074530] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_5_5_2_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.l suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.l ([3701154058453869078] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_5_5_2_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.r suffix638 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_5.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_5.r.r T5_2.r.r ([0, 2669926499980006366, 2544010428115432594, 3493659608884752390, 175, 1958973486365036862, 1652816913093288510, 2642624832330235910, 3494473209835352070, 2670120013448303342, 3345203582709026822, 17, 2606701519205232646, 13, 3084134519472457850, 4610881258316395150, 4526113408735543842, 13, 2310131111199991354, 3462947552291905542, 3611883248157950054, 13, 4349892519023079878, 17, 3318885191584722950] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_5_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_5.r T4_5.r T5_2.r suffix194 = some suffix663 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_6.l T3_5.r T4_5.r T5_2.r suffix195 = some suffix663
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix456)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix301)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix241)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix209)
            · exact ok_root_5_5_2_b7_b0
            · exact ok_root_5_5_2_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix268)
            · exact ok_root_5_5_2_b7_b2
            · exact ok_root_5_5_2_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix316)
            · exact ok_root_5_5_2_b7_b4
            · exact ok_root_5_5_2_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix371)
            · exact ok_root_5_5_2_b7_b6
            · exact ok_root_5_5_2_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix432)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix406)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix405)
            · exact ok_root_5_5_2_b7_b8
            · exact ok_root_5_5_2_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix407)
            · exact ok_root_5_5_2_b7_b10
            · exact ok_root_5_5_2_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix434)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix433)
            · exact ok_root_5_5_2_b7_b12
            · exact ok_root_5_5_2_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_5_5_2_b7_b14
            · exact ok_root_5_5_2_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix621)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix460)
            · exact ok_root_5_5_2_b7_b16
            · exact ok_root_5_5_2_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix493)
            · exact ok_root_5_5_2_b7_b18
            · exact ok_root_5_5_2_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
            · exact ok_root_5_5_2_b7_b20
            · exact ok_root_5_5_2_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix588)
            · exact ok_root_5_5_2_b7_b22
            · exact ok_root_5_5_2_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix636)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix621)
            · exact ok_root_5_5_2_b7_b24
            · exact ok_root_5_5_2_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix623)
            · exact ok_root_5_5_2_b7_b26
            · exact ok_root_5_5_2_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix636)
            · exact ok_root_5_5_2_b7_b28
            · exact ok_root_5_5_2_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix638)
            · exact ok_root_5_5_2_b7_b30
            · exact ok_root_5_5_2_b7_b31

theorem ok_root_5_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.l T4_5.l T5_2.l suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_5_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.l T4_5.l T5_2.r suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_5_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.l T4_5.r T5_2.l suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.l T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_5_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.l T4_5.r T5_2.r suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.l T4_5.r T5_2.r ([3280670024443721602] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_5_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.r T4_5.l T5_2.l suffix664 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_5_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.r T4_5.l T5_2.r suffix664 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_5_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.r T4_5.r T5_2.l suffix664 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_5_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.r T4_5.r T5_2.r suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_5.r T4_5.r T5_2.r ([3278167535923929674] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.l T4_5.l T5_2.l suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.l T4_5.l T5_2.r suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.l T4_5.r T5_2.l suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.l T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.l T4_5.r T5_2.r suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.r T4_5.l T5_2.l suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_5_5_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.r T4_5.l T5_2.r suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.r T4_5.l T5_2.r ([2263683342507322322] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_5_5_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.r T4_5.r T5_2.l suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_5.r T4_5.r T5_2.l ([3263341722844211330] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_5_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.r T4_5.r T5_2.r suffix667 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_5.r T4_5.r T5_2.r ([0, 3002388029539479262, 4609857243629215398, 13, 2588676989326491110, 4133270984616581426, 0, 3511031574630277118, 3227032853560901630, 4239894727110958478, 5, 5, 5, 5, 5, 3484528275913125030, 3745781059977048062, 21, 4609673268336221470, 2841089674365356714, 2850369552309927398, 4611136792949766170, 3826750742262192762, 5, 5, 5, 5, 4547466048221448802, 13, 4377494505525356434, 3583626421982993378] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.l T4_5.l T5_2.l suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.l T4_5.l T5_2.r suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.l T4_5.r T5_2.l suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.l T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.l T4_5.r T5_2.r suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_2.l suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_2.r suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_2.l suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_2.r suffix698 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_5_5_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_2.v) T1_0 T2_6 T3_5 T4_5 T5_2 suffix97 = some suffix698 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_6 T3_5 T4_5 T5_2 suffix98 = some suffix698
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix178)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix100)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
            · exact ok_root_5_5_2_b0
            · exact ok_root_5_5_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix101)
            · exact ok_root_5_5_2_b2
            · exact ok_root_5_5_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix188)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix179)
            · exact ok_root_5_5_2_b4
            · exact ok_root_5_5_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
            · exact ok_root_5_5_2_b6
            · exact ok_root_5_5_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
            · exact ok_root_5_5_2_b8
            · exact ok_root_5_5_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
            · exact ok_root_5_5_2_b10
            · exact ok_root_5_5_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
            · exact ok_root_5_5_2_b12
            · exact ok_root_5_5_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
            · exact ok_root_5_5_2_b14
            · exact ok_root_5_5_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
            · exact ok_root_5_5_2_b16
            · exact ok_root_5_5_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
            · exact ok_root_5_5_2_b18
            · exact ok_root_5_5_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix666)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
            · exact ok_root_5_5_2_b20
            · exact ok_root_5_5_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix667)
            · exact ok_root_5_5_2_b22
            · exact ok_root_5_5_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
            · exact ok_root_5_5_2_b24
            · exact ok_root_5_5_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
            · exact ok_root_5_5_2_b26
            · exact ok_root_5_5_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
            · exact ok_root_5_5_2_b28
            · exact ok_root_5_5_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
            · exact ok_root_5_5_2_b30
            · exact ok_root_5_5_2_b31


end MUB6Joint.Seed0Native.Slab00_06
