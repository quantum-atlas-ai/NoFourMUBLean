import MUB6Joint.FirstArithmetic.Parts.Slab08_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_9.v).add v.v) T1_8 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 0, 21, 2125706985245125530, 1387135072792943106, 825693649484391866, 1360095116590919150, 2533691813890364166, 3476203326486352970, 3128567985310370090] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix12 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7260174749538898, 6996186190694202, 7101803479721954, 716080784303171642, 6310723381028098, 6899992487281754, 2675145800129751978, 2152728755453643202, 1235006644326458530, 1006611579138646022, 0, 0, 2567060006752037426, 2441839360006428242, 2407318844160020486, 0, 0, 0, 3064984083147789142, 2848451026401366950, 0, 3407757777924265274, 3435398629005988542, 3065458823289827334, 1, 3443637488290108182, 3372063147061547014, 2813046541835882502, 2552153795263201286, 3299258726678008662, 3182780313491738662, 0, 2939870998731317254, 2687695997015457798, 4557647946405313862, 0, 3691141249206588938, 3880810591849558902, 3925432441179371370, 3645797716128175626, 3718382273108931534, 0, 3475859772145959406, 3237002115235988110, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix58 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1522674070852101038, 3116498391083969514, 17, 2531031786478507634, 2398100169063084038, 1, 3360537160068885606, 0, 0, 3520005675017187334, 1, 2776718711637061638, 3397977837381144750, 3020193836305645574, 0, 1, 1, 2534340761590521862, 0, 0, 3808445997844697102, 3672854576094646550, 4113441190425883954, 0, 3218711674279976966, 2885695539283214342, 3871600352245064222, 1, 3191523054045511686, 2759555210449149958, 3771976120570217214, 3119543194638156414, 1, 1, 3029147064633786374, 0, 5, 5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix98 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1, 0, 0, 0, 2921917650806239550, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix104 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3877603718203324970, 4517115440110475802, 4030726929890376034, 4513206537501538150, 3526324334408120522, 3299637083613499614, 3443655033629389822] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix111 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3464640310640212186, 4184604922462451658, 0, 0, 3329450494023168254, 3528115060708225030] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix117 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3307674031077795738, 0, 3906309733991056802, 3506109913534263302, 2425472179482877958, 2143720865352074594, 1, 0, 4608164568838783542, 0, 4607830265252668746, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_9.v).add T3_7.v).add v.v) T1_8 T2_9 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix130 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix130 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix131 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([13, 3145474075949508610] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([2956666275473010694] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix134 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([96629479641874630, 1614948822396133382, 1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_7.v).add T4_6.v).add v.v) T1_8 T2_9 T3_7 T4_6 v

theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix139 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix139 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_1 ([1333073753007023554] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_2 ([1595391371757372030] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix141 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_3 ([3010914696490516486] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix142 = some suffix179 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_4 ([0, 4608590874692657574, 4185754655988457478, 4608494190633484814, 4608986321122648502, 0, 4608845540608992030, 4608722567172277110, 21, 21, 4608687511771160942, 4608476633263964614, 9, 4608890083790258382, 4608758374394233102, 4609215320352063702, 4609154001212670238, 1, 4609092814215823574, 4501419590791774214, 4609479799677280454, 4067966260332838918, 1, 1, 0, 1, 4383200401854603270, 1, 4248444479857590278, 1, 4176791386007011334, 1, 1, 1, 1, 1, 3690772577080131590] ++ tail) = some tail from by
      intro tail
      rfl) suffix179
  | decide +kernel

theorem ok_root_7_6_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_6.l T5_5.l suffix180 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_6.l T5_5.l ([4608423396402529322] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_7_6_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_6.l T5_5.r suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_6.l T5_5.r ([4608537341205636850] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_7_6_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_6.r T5_5.l suffix182 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_6.r T5_5.l ([0, 21, 21, 17, 4608484848911893634, 4608440576103982610, 4608234323461055778, 4608128495114782458, 21, 21, 21, 4608713572538287490, 21, 4608485045800912466, 4608208081404052246, 4608049442190275810, 4607830077045695430, 4607548348288722418, 4608476615434429062, 4608414788961018954, 4608208557910303518, 4608032420798473546] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_7_6_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_6.r T5_5.r suffix204 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_6.r T5_5.r ([0, 4608066621338028306, 4608792461969327954, 4608511192949696618, 4607266572085893298, 4608423283769120386, 4607917843192920050] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_6_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_6.l T5_5.l suffix211 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_6.l T5_5.l ([0, 13, 4609065270800466846, 13, 4608774888414225038, 4410686503910311034, 4608968737291837934, 4609056216850465670, 4609337752493154806, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_7_6_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.r T4_6.l T5_5.r suffix221 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.r T4_6.l T5_5.r ([3654627123734054834] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_7_6_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_6.r T5_5.l suffix222 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_6.r T5_5.l ([0, 4608792377319449762, 13, 4608599017908405570, 4599521028700964666, 13, 4609003243268228522, 13, 4608986217607136262, 4609029819771422114, 4608872031589647498, 4608854061035710082, 4609302542132814914, 13, 4609241141305222370, 4474185499151550218, 4608555149305717518, 4608466655556617450, 4608243128571773886, 0, 4608295647180375242, 4608048857907074858, 17, 17, 13, 13, 4608510971305239914, 13, 4608458529410958426, 4608295363125692050, 4608146542936163594, 4607838275375171514, 4608950698554713162, 13, 4608687056248530162, 4509493016518010810, 17, 17, 17, 17, 4608458212065764246, 4266052346295948930, 4608031945143067738, 4607397947359090634, 4608093826625323870, 4607715198935356866, 17, 17, 4608643118859264822, 4518403458900956602, 4608287177722684390, 4607855593077626618, 4608976872375001910, 13, 4608730830970455030, 0, 13, 13, 13, 13, 4609249542626141442, 13, 13, 13, 13, 13, 4608730633603195978, 13, 9, 13, 4609214358388646702, 13, 4608933149724877790, 4077499296338331482, 13, 13, 13, 13, 4608810562219369070, 4608810123747140674, 4608590891830248198, 0, 4608590651102553078, 4608475914826540554, 21, 4608093576670054170, 4609038865542628326, 4546005598628013586, 4608827991196247162, 4608748293246666514, 21, 4608625697390077322, 21, 21, 4609109457532748670, 4609152973646824826, 21, 4608906914819335810, 4608269915871937270, 4607988109596103986, 4607900789143872414, 4607416762788714082, 4608775266295489238, 4608642791813031186, 4608467686473876342, 4608172527111210570, 4608406435601646222, 4608199464793986218, 4608094474871505702, 4607707265618744770, 4608881042640904814, 4608810226666955914, 4608626217894191870, 4608414720123930018, 4609223575090741878, 4348146282429711578, 4609074299257406238, 0, 4609495867477378038, 13, 4609355318967379082, 4195111855919794010, 13, 13, 13, 4609540096958243718, 4330448543142774234, 4609434724213613586, 4465442182687327930, 13, 13, 4609953255887504450, 3979554800417777474, 4609302568292655822, 4186043084148499874, 4609074118998762342, 2155, 13, 13, 4582720492054995862, 3763144523968808770, 4609373194629923430, 4492384615765763258, 4609197513279054574, 2155, 4609918088821490294, 3952498018407654826, 4609830316919866126, 2155] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_7_6_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.r T4_6.r T5_5.r suffix371 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.r T4_6.r T5_5.r ([0, 13, 4167324997601945922, 13, 4393015152114108314, 4563896851055192258, 3978930277134477602, 4014211406549292962, 4238718486709451066, 13, 3442518136772585922, 13, 4437831246045869778, 0, 4509317093534374178, 4607767578993597234, 3951653592480172266, 13, 4050389736360938146, 3406524522427604438, 4608563651412301954, 4608075777038531178, 4203951928434837626, 3654671102878268234, 4347741660666301010, 3609353630982151678, 4490568624758585570, 4111791966834809538, 4050248998998882514, 3361347788749896806, 4238612932511636338, 3099563166279925630, 4607899984220502042, 4463108050521160274, 4401626526663473194, 3618193704562244686, 4608057729569520354, 3171942169690529414, 4059317769818577958, 3708855037098436514, 13, 0, 13, 13, 13, 13, 13, 13, 3772010984620001786, 3182180170205965526, 13, 13, 13, 3528623090989533386, 13, 3483288027309861562, 2722302834693635702, 13, 13, 13, 3753926217492572242, 3137056213098879866, 3735665528017799786, 2884652323176726190, 13, 13, 3200467248550709826, 2525041652874710398, 3127925868650761218] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_7_6_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.l T4_6.l T5_5.l suffix440 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.l T4_6.l T5_5.l ([4609118849661977390] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_7_6_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.l T4_6.l T5_5.r suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.l T4_6.l T5_5.r ([4609646394744841850] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_7_6_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.l T4_6.r T5_5.l suffix442 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.l T4_6.r T5_5.l ([0, 21, 21, 21, 21, 21, 4608731770105062350, 21, 4608450552658560178] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_7_6_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.l T4_6.r T5_5.r suffix451 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.l T4_6.r T5_5.r ([4609074902285879138] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_7_6_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.r T4_6.l T5_5.l suffix452 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.r T4_6.l T5_5.l ([4609795534921106006] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_7_6_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.r T4_6.l T5_5.r suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.r T4_6.l T5_5.r ([4277526847349143090] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_7_6_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.r T4_6.r T5_5.l suffix454 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_7.r T4_6.r T5_5.l ([0, 21, 4609250125521757458, 21, 4609144752668124642, 4609461266776245150, 4609601539988964698, 4609470269018973226, 4609566544494478922, 21, 21, 21, 21, 21, 21, 4609048387241951678, 4609127203650225054, 4608907890237989454, 0, 21, 21, 21, 21, 21, 4609241235090433274, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608362445783614498, 21, 4607953813753488682, 4608960426420683262, 4608933689645720582, 4608749595007197830, 4608617352201291010, 21, 9, 21, 9, 21, 4609048343646561150, 21, 4608784804209919082, 4609461490307596710, 4609672003323290526, 4609391400752685638, 0, 4609584335029035798, 4609759715262514450, 21, 4609671917398238738, 4610014965868757822, 4177818737130071498, 4610006324402652110, 4231914709174429354, 21, 21, 21, 21, 4610032841442861774, 4475214642168825074, 4610059392930374478, 4574416979197421018, 4609435033459909110, 4609575220664345598, 4609294536472732278, 2155, 4609953573732147710, 4231861932759303362, 4609900994775753350, 2155, 4609488076213649790, 4609663550802240366, 4609382767876735478, 2155, 4609989058659565958, 4610375407648842630, 4609980485912904190, 2155, 1, 4609453075326214918, 21, 4609312638275642366, 4609717001997066446, 4610033209653215942, 4609708515124478318, 0, 21, 21, 21, 21, 17, 17, 21, 21, 21, 4609743076265566942, 21, 4609673020810494918, 17, 17, 4610059964177727846, 4610582768325370862, 21, 21, 21, 9, 17, 17, 17, 4610741591702704942] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_7_6_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.r T4_6.r T5_5.r suffix573 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_7.r T4_6.r T5_5.r ([0, 4609443286735283978, 4609293950479018034, 4285544487417464714, 4429624490869393618, 3952454035900541706, 9, 9, 4610138169225324266, 4610164780519450706, 4609364250613220890, 0, 9, 9, 4546313460768409586, 9, 4609100118299109858, 9, 9, 9, 9, 9, 4608933095825299306, 9, 4608396894244698602, 9, 9, 9, 9, 9, 9, 9, 4114592419388548826, 3529423534200687050, 0, 4006418067619178530, 3475125252330785474, 4024388485344692674, 3344503270426742046, 13, 13, 3556489113548745154, 13, 4312821171703056282, 9, 4384905153541777802, 9, 3835809047502596090, 3327007842080402058, 3763896588714092954, 3111006583306489038, 4042297330880964546, 3335399314266618746, 2155, 3010990761353412302, 3529414739344197674, 2948555939833768722, 3389864723261508114, 2597371925389446622, 4465838005632575226, 9, 4609882858472565186, 9, 3763830618176235434, 3092921816195828522, 3628920541003295210, 2678845736370065078, 3466373138645785774, 9, 9, 4610635096476247482, 9, 4592691452552996906, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_7_6_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.l T4_6.l T5_5.l suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.l T4_6.l T5_5.l ([4364987661416591366] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_7_6_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.l T4_6.l T5_5.r suffix648 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_7_6_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.l T4_6.r T5_5.l suffix648 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.l T4_6.r T5_5.l ([0, 4607909396770455742, 5, 4607346790468895094, 17, 1, 4608058929647366702, 4607848365041639662, 4607417227072942934] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_7_6_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.l T4_6.r T5_5.r suffix657 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.l T4_6.r T5_5.r ([0, 4354986888436258546] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_7_6_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.r T4_6.l T5_5.l suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.r T4_6.l T5_5.l ([3825439047966552070] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_7_6_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.r T4_6.l T5_5.r suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.r T4_6.l T5_5.r ([2551825757353219394] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_7_6_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.r T4_6.r T5_5.l suffix661 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_7.r T4_6.r T5_5.l ([0, 4608313600693395526, 4608013863323431454, 4607786208891502838, 0, 17, 5, 17, 17, 4608031936754909670, 4508265962062902482, 17, 17, 4607672013684781550, 4382008057567892674, 17, 17, 4608296008339415462, 4607776411279283234, 4607786234375987798, 4273921447744198154, 5, 17, 4355479076710092806, 5, 17, 17, 4535192722695655430, 17, 17, 4382852663972200454, 4021922303506903766, 4544155898992414726, 3422742110224799090, 4554810798285504518, 3762335283793695718, 4608361773658456198, 0, 4608765732328087974, 3699056190428268010, 4608233989699117686, 3869308969108502314, 13, 9, 13, 4608959512435900782, 3978446492991898898, 4608537660806619678, 4193867209269831202, 4231378148586930798, 13, 4474308646026297950, 1717498743817177742, 9, 3509232105445790614, 4274519678256889926, 3125503466357372378, 9, 2568635092640425658, 4239497784243904518, 3950844353495945798, 4355971641065873414, 3760510756118737910, 9, 3155000245107827842, 4005741415146389702, 2159, 4536621400700116998, 4608546516094857606, 4608279090429419606, 0, 4607918450183922078, 4607364080888091622, 4607426272634462790, 4066756847811818970, 4608476534249472342, 4608128589780841366, 4608059084886254062, 4607355031643387122, 4608103339818508614, 4607672184502424422, 4607681505226637790, 4382008967546950874, 4608626278158287102, 4608379613246264086, 4608270397126091142, 4607742373025453114, 4499515889471877126, 4309951752497590590, 17, 4356086333096919046, 4463371901154095438, 4490552653875298310, 3787533765773440058, 4445763102300930054, 5, 4589219064402964486, 3751505655395456130, 4311257250991333382, 4607786448215339142, 4409831079786692614, 4183850756102279870, 4375036824220246022, 4276115077040443846, 4509828450279833606, 0, 4609100524625871142, 4302837607473964042, 2155, 2155, 4528721277159866694, 3664100516681770322, 4609575161964339614, 2155, 4609197556375912646, 2155, 2155, 2155, 4609856705375518894, 2155, 4609698642081038630, 2155, 4239673963567333382, 4482445031277015142, 2159, 2159, 4132325886347247622, 2159, 2159, 2159, 4203777369735233542, 2159, 2159, 2155, 4096350209248788486, 2159, 2159, 2155, 1, 3572292580332482566, 3689281476662951942, 3287634182527357350, 3415647503900180486, 2866172250472337414, 3343115376415744006, 0, 9, 2008612060002170058, 9, 3500952194418171910, 2883400123985948974, 3473363729866448902, 2405025575543501606, 9, 2353368308293218486, 9, 1532808183661810454, 2730468338897223686, 1306465029440139902, 9, 21, 1, 3662923467867860998, 3698768217270411270, 0, 3859592313738276990, 5, 3734682518904750086, 5, 3761119657569673222, 3008411872018510726, 3967907471807262726, 5, 1, 3725099441091080198, 3779424412863504390, 3323664112012759574, 3126358855872561158, 5, 1, 2531031440867430622, 1, 3055843017814667270, 3361587437647388678, 0, 3582175463221026822, 3252937340393156614, 2159, 2159, 3416201537626800134, 2776944536750182406, 2159, 2159, 3618318772494311430, 2159, 2159, 2159, 3465802937914195974, 2159, 2159, 2159, 1, 5, 2883810645523365894, 1594845153737044190, 2785733401056198662, 1605974836209135622, 2587293989311029254, 339804793926791174, 1, 2487748826932621318, 2992073026988064774, 1919465138218045446, 1, 1975384629408993286, 2713518044228943878, 2159] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_7_6_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.r T4_6.r T5_5.r suffix878 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_7.r T4_6.r T5_5.r ([0, 5, 3688453092325283978, 2893422030046361498, 0, 13, 2603727103920553262, 13, 3118320535968504130, 13, 2928373304907226182, 1829807762976964606, 13, 13, 2425276366890740626, 13, 1675758226521455618, 735564489839042166, 2487386034770278634, 1964243594604706682, 1113459440545169142, 2092185916485712226, 13, 1208908643315719510, 565026738891554814, 1569003098922090094, 4419465003799598282, 0, 3341677367041751506, 3842472508380936290, 3459007558574930618, 2387687700250492478, 5, 3589375500788570466, 4157856560804001674, 5, 3724887242330602010, 2532014148783414790, 2630258322854377922, 5, 5, 2837573627916843306, 5, 3000585756772138134, 3218112211313759906, 2452869709737458234, 0, 3379696439930435746, 2560146859938790598, 2155, 2010206817178533886, 13, 13, 2155, 1669014675912884126, 2155, 2776521951772720294, 2155, 2163593207055556606, 2155, 2407948062672546786, 2155, 1741380132774567926, 2820845920982136850, 2159, 1262302562619490006, 2353614597014124722, 1362893046688808334, 2159, 700424981254381566, 2159, 5, 2155, 1370617797679251142, 2159, 1498300102249086326, 2155, 772781779466141694, 1722952317784751870, 2152788673957984018, 1551516930941122074, 0, 21, 1140077191975926354, 898627054822488314, 6202793987652638, 21, 21, 2432575074889365010, 1840389567291585690, 0, 5, 1324927189606463930, 1164629669295683594, 5, 2159, 6634222214930126, 2154384888864700010, 2159, 5, 1390152809625679586, 5, 2159, 6898250615054054, 5, 5, 6573423576218018, 5, 690184619852560418, 367678786105243154, 2159, 6767005415136398, 7179468246129974] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_6_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.l T4_6.l T5_5.l suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.l T4_6.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_6_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.l T4_6.l T5_5.r suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_6_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.l T4_6.r T5_5.l suffix991 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.l T4_6.r T5_5.l ([0, 4608270800576372838, 4608015652994622158] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_7_6_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.l T4_6.r T5_5.r suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.l.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.l T4_6.r T5_5.r ([4608776530287711674] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_7_6_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.r T4_6.l T5_5.l suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.r T4_6.l T5_5.l ([3434629643354456070] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_7_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.r T4_6.l T5_5.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.r T4_6.l T5_5.r ([2427436853909402682] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_7_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.r T4_6.r T5_5.l suffix997 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_7.r T4_6.r T5_5.l ([0, 1, 4609004389220131038, 4500654846111899654, 0, 4608253053679345894, 4607918724063965918, 4607892774550364526, 4607303529826456558, 4608740859178254486, 4608573457828889230, 4608442135562436878, 4608050579660293014, 1, 4608130070680277606, 4608077664193356030, 4607602837339411286, 4608846635532050478, 4608740909854269950, 4608591892356169878, 4608314805846819566, 1, 4607365214365274342, 4499507814589095942, 4021721864739451758, 4257381378656051206, 4608112255626072094, 4329039145581625350, 4607224657340920054, 1, 4336974151927976478, 1, 4509328067762753542, 4248198824308572166, 4607647213151391822, 4177169222463561734, 4492807317815566342, 4276099215817220102, 0, 4609285792062292062, 2155, 2155, 2155, 4609909816798371894, 2155, 4609804538626785438, 2155, 4582343646772142086, 2163, 4609189640486494278, 2155, 4519873395002236934, 2163, 4609910448082591750, 2155, 4140832785602641926, 2163, 2167, 2155, 4042351333286436870, 2163, 2167, 2155, 4077870600706670598, 2163, 4095683041272184838, 2163, 3970329232681975814, 2163, 3952244791912652806, 2163, 4609471045545164854, 4338930188732628998, 4609172476321579334, 1, 4214033587192070150, 4078310705853956102, 0, 4456313526454951942, 4609602729602703638, 4528248284411199494, 4308896699580813926, 4384783363263143942, 4610534450187149502, 4438844434495430662, 2163, 1, 4609717465207890046, 4393263698447736838, 4609630062254063894, 17, 17, 4294791162487693318, 4610935698412728446, 1, 4168101068169248774, 4014750403972104198, 3678182349900152838, 3898307106337095686, 3066931620442681350, 3862252256079773702, 2163, 1, 1, 4041966167443775494, 1, 17, 3772250889823502342, 3646876051911835654, 1, 1, 0, 1, 3761480279206129670, 3770650404411981830, 3661434483220721726, 1, 1, 3697947219773034502, 1, 2747485886701408262, 1, 3083278598357704710, 3325928351090049030, 0, 1, 2167, 2167, 2159, 3474863145479028742, 2167, 2167, 2159, 1, 3474335971635175430, 3573257117817184262, 2163, 1, 2163, 3371219382605365254, 2163, 1, 2668086497662603270, 1, 2190090219791134726, 1, 2218667253407940614, 2794688536482086918, 2167, 1, 1, 2370559763171770374, 1, 1, 1, 2167, 3618442938640130054, 1, 1, 0, 1, 1, 3262491970624913414, 1, 3146575824776503302, 3344285951770312710, 2163, 3262747237559934982, 1, 1, 2732430557674422278, 1, 1, 1, 1831482303317213190, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_7_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.r T4_6.r T5_5.r suffix1173 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_7.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_7.r T4_6.r T5_5.r ([0, 4609294079157269462, 0, 4256409193361176250, 9, 4482252322117777034, 9, 4004269066209458522, 9, 9, 4608582252173776274, 9, 9, 9, 3170541671511152682, 3536334750811682298, 3026865858564585586, 2054730367507397718, 3806674216942564578, 3198214136747972522, 9, 9, 3646719435176531218, 2696904115245201978, 0, 2155, 3010937855946980534, 2155, 2271979219317136958, 2155, 2516289540053797874, 2155, 1795740227674955774, 4609768612670404010, 9, 2155, 9, 2163, 2642772959071091758, 2155, 1876924386513882830, 2163, 2172926467468426186, 2155, 1569093141128740270, 2163, 1543762708355038662, 2155, 800120315257020398, 3780764354333373538, 2299221200443456218, 2163, 1740494101816884358, 2163, 1759989022798134366, 2163, 1106479963113086518, 1966781162545437878, 9, 9, 3999113468869636934, 9, 0, 4609989219051525298, 9, 9, 9, 4088877040892511658, 9, 2163, 9, 9, 9, 17, 9, 3183848725271013498, 9, 4024258427919069926, 9, 2163, 9, 3391206873485054862, 1913085696159095578, 2163, 1300205528150740214, 9, 9, 3346171851933565662, 9, 2093591738406053826, 9, 9, 2685538064637359330, 2021505966335324846, 0, 2379741092380669266, 2159, 879823329039342878, 2171, 647156352375848054, 2159, 7180000008240854, 2596125401184990198, 5, 2163, 1159336923034549262, 2163, 881528688753736610, 2163, 367652988706405790, 762422911347717994, 440071000650937538, 2171, 6960733882784886, 5, 852732836057101970, 5, 440506990855189254, 5, 2171, 7172106059283534, 323157617146264702, 9, 2193250579348083294, 0, 2839575451305767486, 1893433261547820706, 9, 1877999008966431134, 1183296690152848010, 2163, 674021157777681534, 9, 2103179737499242790, 9, 1080036566730573562, 9, 1190863447889770002, 369074799160324238, 485125163205491170, 7744895866468082, 61417890606373890, 458219267925157482, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_7_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_7.v).add T4_6.v).add T5_5.v) T1_8 T2_9 T3_7 T4_6 T5_5 suffix179 = some suffix1318 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_9 T3_7 T4_6 T5_5 suffix180 = some suffix1318
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix647)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix440)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
            · exact ok_root_7_6_5_b0
            · exact ok_root_7_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
            · exact ok_root_7_6_5_b2
            · exact ok_root_7_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix222)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
            · exact ok_root_7_6_5_b4
            · exact ok_root_7_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix371)
            · exact ok_root_7_6_5_b6
            · exact ok_root_7_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix452)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix441)
            · exact ok_root_7_6_5_b8
            · exact ok_root_7_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
            · exact ok_root_7_6_5_b10
            · exact ok_root_7_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix454)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix453)
            · exact ok_root_7_6_5_b12
            · exact ok_root_7_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
            · exact ok_root_7_6_5_b14
            · exact ok_root_7_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
            · exact ok_root_7_6_5_b16
            · exact ok_root_7_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix657)
            · exact ok_root_7_6_5_b18
            · exact ok_root_7_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix661)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix660)
            · exact ok_root_7_6_5_b20
            · exact ok_root_7_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix878)
            · exact ok_root_7_6_5_b22
            · exact ok_root_7_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix995)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
            · exact ok_root_7_6_5_b24
            · exact ok_root_7_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix994)
            · exact ok_root_7_6_5_b26
            · exact ok_root_7_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix997)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix996)
            · exact ok_root_7_6_5_b28
            · exact ok_root_7_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1173)
            · exact ok_root_7_6_5_b30
            · exact ok_root_7_6_5_b31

theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix1318 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_6 ([0, 3501355201882729362, 3353705138411506314, 1705991126288951978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6_10 : run_root_7_6 T5_10 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6_11 : run_root_7_6 T5_11 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix139 = some suffix1322 := by
  have h12 : allH [] run_root_7_6 suffix1322 = some suffix1322 := rfl
  have h11 := prepend (f := run_root_7_6) ok_root_7_6_11 h12
  have h10 := prepend (f := run_root_7_6) ok_root_7_6_10 h11
  have h9 := prepend (f := run_root_7_6) ok_root_7_6_9 h10
  have h8 := prepend (f := run_root_7_6) ok_root_7_6_8 h9
  have h7 := prepend (f := run_root_7_6) ok_root_7_6_7 h8
  have h6 := prepend (f := run_root_7_6) ok_root_7_6_6 h7
  have h5 := prepend (f := run_root_7_6) ok_root_7_6_5 h6
  have h4 := prepend (f := run_root_7_6) ok_root_7_6_4 h5
  have h3 := prepend (f := run_root_7_6) ok_root_7_6_3 h4
  have h2 := prepend (f := run_root_7_6) ok_root_7_6_2 h3
  have h1 := prepend (f := run_root_7_6) ok_root_7_6_1 h2
  have h0 := prepend (f := run_root_7_6) ok_root_7_6_0 h1
  exact h0

noncomputable def run_root_7_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_7.v).add T4_7.v).add v.v) T1_8 T2_9 T3_7 T4_7 v

theorem ok_root_7_7_0 : run_root_7_7 T5_0 suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_7_7_1 : run_root_7_7 T5_1 suffix1322 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_1 ([2197764214882355354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

theorem ok_root_7_7_2 : run_root_7_7 T5_2 suffix1323 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_2 ([1990599495893780378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_7_7_3 : run_root_7_7 T5_3 suffix1324 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_3 ([2866791369777615214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_7_7_4 : run_root_7_7 T5_4 suffix1325 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_4 ([0, 4607830635567104766, 4608600302710514494, 4608891071086977326, 4609551087828324678, 4093893578217340934, 3416124253665112070, 3788642994221285382, 2792970640158684626, 3942165353741598726, 3389313693405450246, 3654621459689443334, 2875165361618031778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_7_7_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_7.l T5_5.l suffix1339 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_7.l T5_5.l ([0, 21, 4607653806621755490, 21, 21, 17, 17, 4607751538996552730, 4607434724374980314, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_7_7_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_7.l T5_5.r suffix1349 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_7.l T5_5.r ([4571159189546535578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_7_7_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_7.r T5_5.l suffix1350 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.l T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_7_7_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_7.r T5_5.r suffix1350 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_7.l T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_7_7_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_7.l T5_5.l suffix1350 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_7.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_7.r T4_7.l T5_5.l ([0, 4608304640874808922, 4608128289115310274, 4607513095053413178, 4608801225261500138, 4284524141641378154, 21, 4608572877973907442, 21, 4609144702150952450, 4609117712081905850, 4608792857800367034, 4607742150755689706, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4608379510769821130, 4608066707706571050, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4607847772453029074, 4535130071310936258, 17, 17, 17, 17, 4608326657518478674, 0, 4608809866932913762, 13, 4609003544053876186, 4185673648157174058, 4608704863379154658, 4599433067786521410, 13, 13, 3915932659705113314, 4608286860393653594, 4175588927876786658, 17, 17, 9, 13, 3788873096465042526, 4608564091766424778, 4419091170834286866, 4608137957937186298, 4607345668965477266, 4609363892396811514, 3672667911259638074, 4608994946090554946, 3987409711888788394, 4607698548782995394, 4255907118530636998, 4608235058101183494, 0, 21, 4607610182177687666, 21, 21, 4608564400404456778, 4608352821063280762, 21, 4607873906213259810, 21, 21, 21, 21, 21, 4608572989492135890, 21, 21, 17, 17, 17, 17, 4608103013626782794, 4607557290016098282, 4607681247745828194, 4282929406552795562, 21, 4517116827308922682, 21, 17, 4608305512610530246, 4607891820497151786, 4607936506091054282, 4607241536368150818, 4607646432832636386, 4463073649495984650, 4608819663627191370, 0, 4609153283671975258, 4420019158345681058, 4608898549102626394, 4608757175279946362, 4609777308374435218, 3880273298509498586, 4609592933984401058, 4105303746279385738, 4609276660784989402, 4609337597152151562, 21, 4609021358491691474, 4609874322978190610, 4087614803161696362, 5, 4366758815153773122, 4608775395407971394, 2155, 4608415197908272482, 4607864904439597698, 4609531275686028402, 3880044600258783402, 4609232646584341922, 4248935149465443114, 4608951553353106366, 2155, 4608635314835285194, 4607975632256249494, 4609672296491127782, 2155, 4609435222843929866, 4609566210047662786, 4608380709495944842, 4607795261711375470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_09
