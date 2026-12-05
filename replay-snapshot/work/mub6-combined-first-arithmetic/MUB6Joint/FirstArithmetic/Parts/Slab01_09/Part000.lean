import MUB6Joint.FirstArithmetic.Parts.Slab01_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_9.v).add v.v) T1_1 T2_9 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_0.v).add v.v) T1_1 T2_9 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([0, 323904267135796258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([7769024077072242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix3 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix3 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([4197350652243170150] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_0.v).add T4_8.v).add v.v) T1_1 T2_9 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_8 : run_root_0_8 T5_8 suffix4 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_8 ([0, 0, 0, 0, 3291045469688805714, 2400414406227658674, 3245855876794026826, 2643230357229606146, 3601846165436709170, 2615900894712151078, 13, 3372036273578928674, 3836236094118090706, 3493838940914697946, 2408902438747843514, 3819049211510851570, 0, 0, 0, 945752987342775754, 5, 855039851077048434, 1310543951997878942, 944918012279964630, 1089367168422327578, 8969141059394082, 342270109816072034, 5, 5, 0, 231, 231, 227, 231, 231, 231, 227, 231, 1238485806245514170, 2444843393774563326, 648514960011657174, 2245898993413599230, 1652543992902445258, 2624696988421753878, 1062845353206860802, 2480467760507269118, 2499495097227139330, 3407880885219331246, 5, 3425517885160701950, 2832760727337092258, 3989174296070031970, 2588855080052594642, 4249966243727023790, 2706087992172113486, 1211412828162891166, 2498373568971898878, 2985486335443667890, 1544731286219471354, 2913358956943187966, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 227, 3461361072680738054, 5, 5, 5, 2146301623004520446, 5, 5, 1174381269035785542, 2290530636530180094, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 1697756204893773830, 1273574879774933614, 1561989535793332950, 1913085189343453510, 846479298886649090, 13, 1841424274188976358, 2156350397375873030, 0, 2715032865508959222, 3718592310904023186, 479, 231, 13, 13, 2831748224990339694, 3916249318199658410, 13, 13, 1634327285188192330, 2678445515634543610, 13, 13, 3157019128085610638, 4466748400467723898, 3157019988146459046, 4610314829613246882, 3156263146207674374, 4610234901183169778, 13, 1887004119690348130, 3111323243229457226, 2237871208158929918, 13, 2407967216751351698, 0, 227, 227, 5, 5, 2614842202233132322, 4608862943529589554, 2434022043214157762, 3460024625927298018, 1125333160134105938, 2569990213166833662, 5, 2362069614147411694, 1669942804338780050, 2777076107706985410, 1660149690492361082, 2659279861444517534, 5, 4403149681677310098, 5, 5, 2966440216631833278, 4609400557285914594, 5, 5, 5, 2948601059175571030, 5, 5, 2003482388223317378, 3345070620559612578, 5, 5, 1044831126630038506, 2120953537957371758, 1210664886548307174, 2021101437404061550, 1877363335651387594, 2579520256239848210, 1589027828094098186, 2471451458160188990, 2580182158136055410, 3462728941633018618, 5, 5, 3355178633835737286, 4611585359417988746, 5, 3308590667197847874, 2706659645031996998, 5, 3138573540191599242, 2867760390840785906, 3245591663280428370, 0, 3065755163485266526, 3547200440508466786, 2767876478309700922, 3825904734960105482, 3681516782093878738, 2209983299123750986, 2768104093583092330, 4466686830444798710, 3236691103768195806, 4105700516367963626, 3327047426699073938, 2633704189507018342, 3011307269172456162, 0, 4214120849235515210] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix210 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_9 ([0, 0, 3592536445696519214, 4024889861728643706, 3174215307076374022, 0, 3817628620752441286, 9, 3407265211382579198, 3654611423642648574, 4375906750123445614, 4222248547587657326, 4240113474442633142, 4212722847624208382, 2984879834696880126, 9, 2741224446706073598, 3209238339153571838, 3155695134563912958, 3227576910305902590, 3582913151577010174, 3880952239879781886, 9, 3407564596364451350, 3799122607501402110, 4610582817973107650, 3961392443479301294, 4510514825637773310, 3381531196600934398, 3047742183458217974, 3362616019163693054, 3692111672900840790, 3565690427891785526, 3817452441931784190, 4132827715047579646, 0, 3934158163676277130, 4428868028218620914, 3218173784441097254, 4609681203191421474, 3727502754622200854, 4123529249729597022, 3309235336680701750, 3809126295683055614, 3236496046264920922, 3727811901074185462, 4115231298518515710, 4457376234128546538, 3565914633665519398, 3809144300110135294, 3646552310547201026] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix261 = some suffix262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([3583160218556493038] ++ tail) = some tail from by
      intro tail
      rfl) suffix262
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix262 = some suffix262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix262
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix4 = some suffix262 := by
  have h12 : allH [] run_root_0_8 suffix262 = some suffix262 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

theorem ok_root_0_9 : run_root_0 T4_9 suffix262 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([0, 2551687017855457818, 0, 5, 5, 5, 2803396058653137698, 5, 5, 5, 2353554446971051238, 5, 5, 5, 5, 3091863200119920738, 0, 9, 3271373986759449002, 9, 5, 9, 3352244866700441466, 9, 9, 2740687093318556726, 5, 9, 2938554905239959994, 9, 5, 5, 3726492541458380242, 5, 2957089367715224162, 5, 3344230990301460618, 9, 3172418300458048106, 2624095690661305622, 3227374541793664166, 3019708899893713786, 5, 3425305742536612194, 5, 5, 3326454600562645882, 0, 0, 5, 3325479234385747302, 2596714053573287750, 2911763108026392326, 3370831244924723198, 5, 5, 5, 5, 5, 3600990149791456902, 0, 3959870300337740974, 5, 4238648532305418802, 3451868436286676750, 3825315618199527422, 2992142021688302878, 3352578086864513906, 3360970230200515702, 3753479331469335218, 5, 4608643394653132962, 3434259559416339606, 4041990129533853566, 5, 3870861479985380114, 3433582488696396578, 4149777333898714606, 3271391844595931906, 3002450766720933278, 3380876245657984670, 3502085279609593126, 3709268454113787318, 3172831192584035282, 5, 3519898694700767954, 3700095266888621182, 5, 3074455893245435182, 3272781333352422958, 3484150767001017446, 3646420927463300462, 5, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix357 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([2074367726108809170] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix360 := by
  have h12 : allH [] run_root_0 suffix360 = some suffix360 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix360 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 1400078859396645922, 2200984792154580322, 71465494140256406, 0, 0, 13, 7905191939073014, 6433291971127706, 364800346124671922, 7198619735300410, 24589439396870714, 2136310750148012738, 0, 3555785427805202346, 0, 1804168911820480678, 0, 3744382725219055802, 3563685535451109826, 3208973072125225562, 9, 4105163680184801130, 3519274473545013498, 3465520969190218370, 0, 3933340129192188410, 3635509938534767194, 3308025875480562338, 3645233087362718690, 4177159366362798434, 3564222328499870154, 3673063735834491642, 3537578399952280346, 3609653422866832314, 9, 0, 0, 2200053897375962898, 9, 2603105834729003490] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix402 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 9, 0, 1318715033302094094, 17, 3949663934497893502, 17, 0, 4021959220254854486, 0, 3442588506753198146, 3406506933343750258, 3950057877117311538, 3661537547723770322] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix416 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3387670099286775994, 3904626470206315138, 3244403733985896514, 3661432571976440194, 0, 0, 0, 0, 3092915009096888326, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix426 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4608248094106678050, 3563745890688464458, 3599976997661931482, 3128084199801448026, 3744795873699337258, 4573035992704250310, 4220959174864549530, 3897144204491450498, 13, 4347284265078982530, 0, 2903424926997217286, 3466199207011934214] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix439 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2921200091642877138, 0, 0, 3118832010320146838, 3483667315864629446, 3308210592517625138, 0, 3664268500956999686, 1, 0, 0, 13, 4357865964993564694, 4168566251908358150, 3628168476627690486, 4339449070029148166, 4006130334083141638, 3747000965991523294, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix458 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3038479060477932078, 0, 5, 5, 2577741764639060862, 2568787393498837774, 5, 5, 5, 2775698027480871254, 1, 2532178046442533558, 2451236364209877574, 0, 2902492797711938126, 2938925785462862462, 3163736665973846446, 3182111266193797614, 2668253321084531550, 2767728044763247518, 2785408449670804206, 2893846366436455198, 5, 2839766772112946174, 5, 3055930595000447886, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2596485105031574738, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 2677594299469657014, 5, 5, 13, 5, 2965604868695183366, 1, 3128191285290905606, 2839284726064214222, 2911825761457402030, 2956562922743992326, 3020043948019101702, 2866322963261550950, 3073576283771236598, 3119139354245591318, 0, 5, 5, 5, 5, 5, 2865866458892595990, 5, 5, 5, 5, 1, 3063901809195086126, 2928564907458687566, 0, 3235583179523879470, 3145212574514017270, 3073374779898589998, 5, 5, 5, 13, 3298475691317653718, 3181161829632045614, 3519476403378582126, 0, 5, 5, 5, 5, 2794002310303314542, 5, 2704202902343250278, 5, 5, 5, 5, 1, 1, 1, 2856779872213135718, 2758052361233469446, 0, 3235829315685839158, 3245179330925342726, 3019577746301907534, 3326314560746418798, 2974893413591150838, 3353819617502949566, 13, 13, 2839292611766776710, 13, 2722620933591265886, 13, 1, 3511006186704711686, 1, 1, 3145493457930285278, 3583018971718217870, 3019884983721086982, 3398934062683369478, 0, 3192212115536113838, 0, 0, 3245337703616278534, 3493325357065302022, 2614896126557417622, 3020439539752628550, 13, 1651125137187009286, 2498231900439573294, 1, 1, 1, 2984340443752673286, 3146196446030098438, 3353783373888393222, 2425647679766319110, 2840514526640156678, 3771758949853733930, 0, 2541660337057297254, 0, 2812438517567713862, 2677207923993604998, 5, 2794485158583989778, 2893064322144006398, 2838457919308034782, 3082311232716272574] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_7.v).add v.v) T1_1 T2_9 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_7.v).add T4_0.v).add v.v) T1_1 T2_9 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix625 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([0, 4578996369509013426, 0, 3971282073040958294, 3444800722400166774, 3620072400155399770, 3120990484359775770, 0, 2930710362232350994, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_9 : run_root_7_0 T5_9 suffix635 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix635 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([0, 1685923631571400066, 21, 2469330425051345598, 2253386440299770302, 2072639789965767686, 1577476970629821374] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_7_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.l T4_0.l T5_11.l suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.l T4_0.l T5_11.l ([2398116851390346386] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.l T4_0.l T5_11.r suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.l T4_0.r T5_11.l suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.l T4_0.r T5_11.l ([2335163205074023506] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.l T4_0.r T5_11.r suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.l T4_0.r T5_11.r ([2578682808155174042] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_7_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.r T4_0.l T5_11.l suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_7_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.r T4_0.l T5_11.r suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_7_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.r T4_0.r T5_11.l suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.l T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_7_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.r T4_0.r T5_11.r suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.l T3_7.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_7_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.l T4_0.l T5_11.l suffix646 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.l T4_0.l T5_11.l ([0, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_7_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.l T4_0.l T5_11.r suffix654 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.l T4_0.l T5_11.r ([2308299292839769570] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_7_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.l T4_0.r T5_11.l suffix655 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.l T4_0.r T5_11.l ([0, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_7_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.l T4_0.r T5_11.r suffix663 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.l T4_0.r T5_11.r ([0, 2533215674776417634, 2326322685044323562, 5, 2587601024621475602, 5, 1911692546585655130] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.r T4_0.l T5_11.l suffix670 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.r T4_0.l T5_11.r suffix670 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.r T4_0.r T5_11.l suffix670 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_9.r T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.r T4_0.r T5_11.r suffix670 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_9.r T3_7.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.l T4_0.l T5_11.l suffix670 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.l T4_0.l T5_11.l ([0, 2937906932452684782, 2667576631840732014, 2839003585352561502, 9, 3046028559899423094, 2874848038004716238] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_7_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.l T4_0.l T5_11.r suffix677 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.l T4_0.l T5_11.r ([2866746367919780430] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_7_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.l T4_0.r T5_11.l suffix678 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.l T4_0.r T5_11.l ([0, 2568655752633774822, 2758123475771060918, 2641276159026786750, 2496941308673782766, 1, 1, 2749011131380003262] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_7_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.l T4_0.r T5_11.r suffix686 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.l T4_0.r T5_11.r ([0, 2983663924785705630, 2902906934778655094, 1, 1, 3100793197459116350, 2885086505623859206] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_7_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.r T4_0.l T5_11.l suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.r T4_0.l T5_11.l ([2397915155154318370] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_7_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.r T4_0.l T5_11.r suffix694 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_7_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.r T4_0.r T5_11.l suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.l T3_7.r T4_0.r T5_11.l ([1984006330909717238] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_7_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.r T4_0.r T5_11.r suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_9.l T3_7.r T4_0.r T5_11.r ([2461809635564688442] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_7_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.r T3_7.l T4_0.l T5_11.l suffix696 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_9.r T3_7.l T4_0.l T5_11.l ([0, 5, 2793562917411222682, 2478223060302296090, 2658665940475966490, 2613419155310769570, 2208007271437301018, 2424479000060491050, 5, 5, 5, 5, 5, 5, 2154060566610572810, 17, 2982481134463480606, 2676183652336923318, 2883661341644550742, 2820281432167937114, 2414895927945851870, 2649404066806887334, 2847082711653282842, 2495793290989794206, 2694259279967286118, 2630813464259458378, 2171437609736205498, 2405941260427719850] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_7_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.r T3_7.l T4_0.l T5_11.r suffix724 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_9.r T3_7.l T4_0.l T5_11.r ([0, 3010069718720574722, 2893204723941241930, 3172867318531167466, 2677058621753218450, 5, 3163419945434347242, 2703868487016641882, 3037609255365506586, 2667576270442723074, 2433661665833645698, 2758412930201253746, 3235038723057906486, 3154264089358758430, 3537597393308480062, 3108885482822431906, 2974076484030821278, 3208834963805410506, 3099657755074491490, 3433416115601011994, 2982889465791378278, 3388775703246795726, 2919430567403451834, 3253246179776796338, 0, 2775201210532099554, 3000658079491552802, 2685243567269475714, 2964796373913826738, 2568035782048610026, 9, 2433042168256919226, 2649606135689877298, 5, 5, 5, 2775486714162968138, 5, 2622219457233156018, 2252748572531357490, 2478249387529074602, 2973218856924869802, 3234717708478051498, 2937304409215857674, 3279916389598491606, 2748021454900557282, 2991505942245275154, 2649056638144607610, 2955639881537156498, 2837952461346436386, 3090435274652513586, 2766000411948086426, 3081577540377113730, 2603756664758728266, 2829217914601600650, 2468745450241390082, 2748293841667749426, 0, 9, 3172471743453009498, 3126978324572665618, 3127224460558448330, 3307966081762088874, 9, 2712972717375264842, 9, 3572870018083321042, 3744296946144105406, 3862040940532692202, 9, 3172410376960177730, 3406060729957086570, 3536928804431721610, 3978993389629379890, 3108832208006092530, 9, 3118103169792366242, 3316920744976725890] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_7_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.r T3_7.l T4_0.r T5_11.l suffix802 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_9.r T3_7.l T4_0.r T5_11.l ([0, 2316269369920844726, 2514753011142620038, 2055280511223329566, 2298861669834551990, 1955999197912102090, 2181513292990641338, 1785504406427399202, 5, 5, 5, 5, 1604542428130309546, 1821049238134453690, 1208920320333837690, 2550289536731050502, 2775838773416554846, 1, 1, 2180933047854035774, 2442519950527558326, 2073638262169137462, 2306879549754831630, 2532415480707150470, 2009883875756470838, 2262568844834894126, 1856440714120918082, 0, 5, 2342829421712373018, 5, 2153801399983404218, 1937303364203181626, 2054599204247959122, 1694205793009661458, 1793513622828217898, 5, 5, 5, 5, 5, 1856300040440510170, 21, 1523148060329244370, 2387522478181184530, 2585874285469889454, 2234496882384565150, 2450889467922215654, 2117289045607314754, 2270604895222494490, 1892197085449549034, 2045539331946312858, 5, 2405571902207685706, 2045196130278437938, 2207519089126011822, 1946011505283560890, 2072279334541850026, 1684881943440651650, 1775147372590921042, 1307278709853516718, 1460928609211380422] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_7_0_11_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.l suffix865 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.l ([2767358918169457542] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_7_0_11_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.r suffix866 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.r ([3110142216115319758] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_7_0_11_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.r T5_11.r.l suffix867 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.r T5_11.r.l ([2605607443543093862] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_7_0_11_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.r T5_11.r.r suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.l T4_0.r.r T5_11.r.r ([3020606519189172822] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_7_0_11_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.l T5_11.r.l suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.l T5_11.r.l ([2470165666364126434] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_7_0_11_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.l T5_11.r.r suffix870 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.l T5_11.r.r ([2740821036214351338] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_7_0_11_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.r T5_11.r.l suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.r T5_11.r.l ([2110317449470538762] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_7_0_11_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.r T5_11.r.r suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.l T3_7.l.r T4_0.r.r T5_11.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_7_0_11_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.l T5_11.r.l suffix873 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.l T5_11.r.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2893072730838529410, 5, 2812324442368111850, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_7_0_11_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.l T5_11.r.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.l T5_11.r.r ([2902905620778710338] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_7_0_11_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.r T5_11.r.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.r T5_11.r.l ([805626237585192158] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_7_0_11_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.r T5_11.r.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.l T4_0.r.r T5_11.r.r ([2696487134956614666] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_7_0_11_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.l T5_11.r.l suffix909 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.l T5_11.r.l ([0, 5, 9, 5, 2100782407014414442, 5, 5, 5, 5, 2316216669879400082, 2559815394780944138, 2091221397975070306, 2370954404191721178, 2028004083230570434, 2253641126302619730, 1721944052351367130, 2001703404190693514, 5, 5, 5, 2037564680599238618, 5, 2001263590949943562, 1397552843598067874, 1578241825196349858] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_7_0_11_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.l T5_11.r.r suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.l T5_11.r.r ([2533690105151862506] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_7_0_11_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.r T5_11.r.l suffix935 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.r T5_11.r.l ([0, 5, 21, 1767208489781818930, 2056186069363160738, 1281180301363508722, 17, 1262831998632720386, 1587785594715052266, 5, 1497712975547463730, 21, 287462256457808138, 21, 799690715448605402] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_7_0_11_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.r T5_11.r.r suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_1.r.l T2_9.r.r T3_7.l.r T4_0.r.r T5_11.r.r ([1967234402048013930] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_7_0_11_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.r T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.l suffix951 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_1.r.r T2_9.r.l T3_7.l.l T4_0.r.l T5_11.r.l ([3100572626100154550] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_09
