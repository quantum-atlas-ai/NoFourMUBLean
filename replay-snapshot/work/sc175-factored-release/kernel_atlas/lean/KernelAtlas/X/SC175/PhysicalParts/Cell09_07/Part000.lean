import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_7.v).add v.v) T1_9 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2830855421405161794, 3173182122408024690, 2939144990527330746, 5, 9, 277906687813211442, 5, 5, 2039275264948575074, 2003317111568472618] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2021155048785510406, 2336139514907332614, 0, 0, 2174770146458030622, 450356097262697218, 0, 1445652821688030386, 2021366575411500514, 5, 0, 5, 0, 2417410722913851602, 2840686905182394994] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 2732995721209454598, 0, 0, 2409421866299490518, 2661624128297758806, 1914025666518934594, 2157220699046802450, 2904351357041688582, 2940266371610591238, 2661042447431434990, 2841679013944844574, 2931311201840506058, 0, 2985479651675082950, 2490487694149424134, 3084961870131814478, 3485368700788282450, 0, 0, 1805939730283484810, 2526180749113820314, 2679004069348214530, 0, 2103177850957272682, 2751695265509606350, 3120990958855394206, 2517507912903018034, 3156860696608642730, 3110590742007912778, 3809927054414060458] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3002713486165517278, 0, 3084363220142899470, 3021066534645736390, 0, 0, 0, 13, 13, 0, 3174531969637573262, 3228258505867019610, 3120057765432919874, 3889774169927194842, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([21, 0, 21, 3380417720370252162] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([21, 4538895788874556310, 21, 4610368263482180762, 4593397056533435446] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix83 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 3227122702620752910, 0, 3503798071643764490, 4610067886405912002, 0, 3863108787131793414, 21, 0, 4062244099407306790, 3927135221335303038, 3954156974054162582, 3084962980945803026, 0, 4610165661990215998, 4079485072309230026, 21, 0, 0, 3425982920327585798, 21, 0, 0, 3736928713056067590, 3826486447895527430, 4007774702066996270, 3790441364945113974, 0, 21, 21, 0, 4610795560964900486, 4610149254768887034, 5, 4463074844333947266, 4608847485691592894, 0, 4607743602612221426, 5, 21, 5, 0, 5, 5, 5, 5, 5, 1044262244344404642] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add v.v) T1_9 T2_7 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_7 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix134 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([0, 0, 4392532833949283254, 3236796118435004422, 0, 1, 4123380114116673974, 3484590090904018950, 3434988682482844230, 1, 3825546030555422726, 0, 4581578721959403526, 4607541018307597794, 4607558832814260990, 4102786616887113810, 3913881328390511170, 0, 3555962641416429574, 3398679362767294470, 3843604117254561798, 3546911512993140742, 3898156486004465670, 0, 3970012186581475334, 0, 4608810571869667702, 687, 1, 4607997582064284818, 687, 687, 1, 687, 4608235118955938454, 687, 4608094578927157838, 4607496805772162418, 4608924912288030862, 687, 4608661360067281054, 687, 4419685604310279078, 687, 4249190357735604870, 687, 4104398626410567026, 495, 687, 4490526094809929474, 4518808682088432350, 687, 4608643489185915454, 4311023691930146282, 4608244044233236974, 3592325050363969542, 0, 3871547575125901454, 687, 4123379993246375942, 687, 3389987870145667454, 687, 3790570742646226990, 3700287644276589182, 4141359293182484486, 687, 4276089419303673862, 687, 3682625088918462470, 687, 3880344062974976006, 4177370137849962782, 3754313247577023142, 687, 4168398122858316094, 3924843446972638346, 3353800743678337806, 687, 3691385997903528422, 3619126094128022554, 4240341367820951990, 687, 4609293678658060406, 4122527245280482514, 3610356388991271502, 687, 4042455662773665998, 3907031152444466126, 3664022382561779718, 4312109386314047494, 4590427702819241990, 0, 495, 687, 4607602555820278622, 4436052680268093074, 1471, 687, 4608121044297793982, 1471, 4517117653425718594, 4003707467820939402, 4535132034763867290, 4093779434565220242, 1471, 1471, 1471, 1471, 495, 495, 21, 4463074012213540834, 495, 495, 4608103160573436758, 4580527727203153578, 495, 495, 21, 4120800800815962266, 495, 495, 4607567208532632714, 4418038093090011082, 4473145219913048070, 4607277349779678298, 0, 3654901112784400390, 3897928238297432070, 3735790087371247622, 3996770098863759366, 3443574767413874694, 3565154167807938566, 3537956961581682694, 3699989658200985606, 3807654441972281350, 363, 3879544987661152262, 4221457954113421318, 363, 363, 3627756592896864262, 3834737406430474246, 3871047150589542406, 4267152520023351302, 4293936906659930118, 3619214801113198598, 3853384029179764742, 3682080649749946374, 3934167639507312646, 4086780510195212294, 4608758116822392870, 21, 4608582418241560590, 3744999274785542150, 363, 3807865101964230662, 4131895418154590214, 0, 1471, 687, 1471, 1471, 1471, 687, 1471, 1471, 363, 363, 1471, 1471, 363, 363, 1471, 1471, 4608968523846836702, 687, 4608722653872365966, 4374100406273045858, 4069415687962083638, 687, 4447340056606343174, 4140691005572850706, 363, 1471, 4608120829876183774, 1471, 363, 363, 4608819402104676534, 1471, 3915652675033456646, 4608270329114911014, 4609460847249309758, 4014318018158311138, 3853541972650664198, 3763074225323238682, 4168002676838458142, 4608314052015727438, 4202410119297767666, 4607259337331816234, 4609372791645593678, 4014291406541166306, 4428930409092726790, 4473210264141902994, 4014151806440611846, 4266668469447489482] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.l suffix343 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.l ([0, 3261927832837691834, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.r suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.l T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.l suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.r suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.l suffix347 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.l ([0, 3244510778849499346, 2568839597110860618, 3770895622761240346, 2964778252687645298, 2903107088446748586, 2281136394162150242, 3492524803599627722, 2848159033284631058, 3020051085047167266] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.r suffix357 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.l T5_5.r ([2190907033442589410] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.l suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.l ([3537201530153432074] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.r suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.l T3_8.r T4_0.r T5_5.r ([2649799292495075842] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.l suffix360 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.l ([0, 3342452078541806226, 5, 3733764066540263858, 5, 3432005462210386794, 5, 3634412436062427762, 3215911905029790666, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.r suffix371 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.l T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.l suffix372 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.l ([3458868962412993114] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.r suffix373 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_8_0_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix374 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_8_0_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r ([2667523282428763066] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l ([3923240174175131722] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_8_0_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r ([3054432739928316666] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_8_0_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix409 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_8_0_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix442 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_8_0_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix474 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l ([0, 4059257257409197410, 687, 1, 3977660914668459882, 3825702828548203682, 687, 9, 9, 687, 687, 4607848220273251418, 4175291953598019546, 4059441777794385058, 687, 4446399699596010302, 3950779916953786114, 3852197184716535482, 687, 9, 687, 4013878544219698978, 687, 4328853587234477546, 3968390073140910266, 3816326562753304130, 687, 4149311606231045378, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_8_0_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix503 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r ([0, 687, 687, 9, 687, 687, 9, 9, 687, 687, 3500024962876447242, 3090417436315360026, 687, 687, 3459843963526060466, 3000630999114586874, 687, 687, 687, 687, 3414658716870384210, 687, 687, 9, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_8_0_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix528 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 3751505991834245594, 687, 687, 687, 687, 687, 687, 687, 3832807782004824634, 687, 687, 687, 687, 687, 3535596809357368154, 687, 3796541790895553186, 3405018920027954082, 687, 687, 3832728685845158490, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_8_0_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix561 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r ([2775192168170527798] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_8_0_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix562 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l ([3877606610100656538] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_8_0_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix563 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r ([3153063640106539914] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_8_0_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix564 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 363, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 363, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_8_0_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix597 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r ([0, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_0_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix630 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l ([0, 1471, 687, 4607391381496599842, 4237894228472027258, 279, 687, 279, 4193359051356329858, 1471, 687, 4363995163480979010, 3949664186807982338, 279, 687, 279, 279, 4220468446842001346, 687, 4544428690289055346, 3950059418799839546, 4004967990319175354, 687, 4364961437421639002, 3932449142562986106, 4345980447788914850, 687, 4400023728990631778, 3949734341105424842, 1471, 687, 4607479059269023226, 3986053005710465322] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix663 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r ([0, 687, 687, 3517749416565938802, 3117219363556432738, 687, 687, 3464022511220431386, 687, 687, 687, 3553479464081955562, 3153019693967612850, 687, 687, 3481703053113957026, 743, 687, 687, 3423428696357214882, 687, 687, 687, 687, 687, 687, 687, 3441197070407441146, 3135189815901821850, 687, 687, 3387417482942749378, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_8_0_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l ([3180994594452019890] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_8_0_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix697 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_8_0_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix698 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l ([3554384508549601730] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_8_0_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix699 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_8_0_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix700 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l ([3127566228273502770] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_8_0_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r ([2577960784898300882] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_8_0_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix702 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l ([3582016584719489146] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_8_0_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix703 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r ([2946930593490803458] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_8_0_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix704 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l ([3216535671963392874] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_8_0_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix705 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_8_0_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix706 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l ([3562873201954396842] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_8_0_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_8_0_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l ([3117926461562952482] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_8_0_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r ([2631617330131508278] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_8_0_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.l ([3671345977261824458] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_8_0_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r suffix711 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_8.r.r T4_0.l.r T5_5.l.r ([3000551954351922050] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.l suffix373 = some suffix712 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.l suffix374 = some suffix712
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_8_0_5_b12_b0
            · exact ok_root_8_0_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_0_5_b12_b2
            · exact ok_root_8_0_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_8_0_5_b12_b4
            · exact ok_root_8_0_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_8_0_5_b12_b6
            · exact ok_root_8_0_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_8_0_5_b12_b8
            · exact ok_root_8_0_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_8_0_5_b12_b10
            · exact ok_root_8_0_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_8_0_5_b12_b12
            · exact ok_root_8_0_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_5_b12_b14
            · exact ok_root_8_0_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_0_5_b12_b16
            · exact ok_root_8_0_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_8_0_5_b12_b18
            · exact ok_root_8_0_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
            · exact ok_root_8_0_5_b12_b20
            · exact ok_root_8_0_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
            · exact ok_root_8_0_5_b12_b22
            · exact ok_root_8_0_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_8_0_5_b12_b24
            · exact ok_root_8_0_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
            · exact ok_root_8_0_5_b12_b26
            · exact ok_root_8_0_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_8_0_5_b12_b28
            · exact ok_root_8_0_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
            · exact ok_root_8_0_5_b12_b30
            · exact ok_root_8_0_5_b12_b31

theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.r suffix712 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.l T5_5.r ([0, 5, 5, 2082521403533302918, 2505525560013233098, 5, 5, 2172268206801034462, 5, 2595245975018675238, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.l suffix727 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.l ([0, 4211909702303102074, 3459685977373546810, 3931649831223253010, 3517380392833260242, 4490095687421736362, 3544674308972354066, 3886613757975369842, 4175239151270107154, 3360448627376921274] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_8.r T4_0.r T5_5.r ([2838137044457233226] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.l suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.r suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.l suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.r suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.l suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.r suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.l suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.r suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_8.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.r suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.l suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.r suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.l suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.l ([3036985027935083426] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.r suffix740 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.l T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.l suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.r suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_8.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_9 T2_7 T3_8 T4_0 T5_5 suffix342 = some suffix741 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_8 T4_0 T5_5 suffix343 = some suffix741
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
