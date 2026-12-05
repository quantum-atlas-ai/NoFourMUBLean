import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_5.v).add v.v) T1_7 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2058141592518604834, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3156325220533409906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3029881769676511610, 4611383878941168002, 0, 0, 3916618754936775770, 0, 0, 0, 3610224446610908166, 3299669586411066150] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix13 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4610241055202678690, 0, 0, 0, 5, 4069565478387850082, 4609416814462794186, 4311828386705054830, 4608252521252068154, 21, 4438825205126096810, 4609539959041254746, 4609118578943715554, 0, 21, 0, 4608783942467733346, 4607531611159706074, 4609249902896546574, 21, 3931273044177702314, 0, 3537858989399796218, 3825913443304070982, 4356599327730032078, 3118848301724470406, 3790113344764315418, 13, 4240270996539288362, 0, 21, 3934087795796059858, 21, 4608625457298622730, 21, 4366530116653384566, 21, 21, 0, 13, 3465687045725227642, 4212985516957206938, 0, 3798786292894902290, 4005679196971484618, 13, 13, 0, 3744092565515803918, 3563144969935920742, 4327965310008261910, 4608269611762104306, 21, 4185735221726095506, 4608686747618453026, 21, 21, 4607759489612553138, 4607645531141040314, 4607469003447822618, 0, 2974003726165155838, 4256530740033888118, 13, 13, 13, 3681200121624784054, 4536303508883245450, 13, 13, 3726139360281250058, 3961109393242236194, 4060109420358595310, 13, 3546927761080657154, 0, 21, 21, 4420186284641977490, 4609082622862631638, 21, 4608397197092832946, 21, 21, 21, 4609531094313607606, 21, 21, 21, 21, 4608352804186047730, 0, 13, 13, 4113827160259839938, 4608853820987458826, 13, 13, 13, 13, 13, 4555399825640723406, 4609205879054643782, 13, 21, 3915633592049350258, 4365773652845619322, 13, 13, 0, 4023552857523762306, 0, 0, 13, 13, 13, 13, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix132 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 21, 0, 21, 0, 4562433654471483390, 3316198045327765502, 1, 4608190843833215770, 4365580136664919678, 3869618611461574238, 21, 3942558432529099822, 0, 4219878977576709350, 3796540904896948970, 4139287682610237438, 4192856318948265166, 3643418413229141854, 3458770949319879870, 3968893935515340358, 0, 21, 21, 21, 21, 4526123631795439762, 4608216094001269754, 4607758946759063978, 4309951484334107586, 4490094867244797646, 4003706288875637798, 21, 4176323400796646234, 4346963207523961482, 4607451555713756654, 4228885678280608886, 0, 4607275359622748082, 0, 2560366762904538990, 3064822697200127438, 0, 2965294905316421046, 3352191057041222634, 13, 3036416796885921790, 3607388581094678430, 2901734336501276366, 3379775604221971434, 3654187318479338002, 13, 3662531287202275230, 4436050473396314006, 3298244617181953574, 13, 13, 3914885923135311566, 4139463372316724774, 0, 3644480830282512938, 3861045038317819978, 13, 4057748595371850738, 3617560386435161118, 2146387441192906038, 2479425115225140210, 0, 3010533212124412274, 575114956835462486, 1831276205134793482, 1774189559593007318, 2587960106866928122, 0, 3520434098100656762] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix207 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3787622110913646206, 3634411531672325462, 17, 3261738180523511446, 3877622618042785790, 3224583536458726606, 17, 3046157387099078486, 3414542161117413094, 3278626070873234282, 1525093002865015730, 3264650194120135142, 2822927891651761354, 2030081391282002938, 2724121525777182726, 2382349339025305606, 3128437565480167794, 2399172461283041286] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix225 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3019473684573536262, 3045189077852950526, 2837275351109955246, 2739528951136005742, 2765314646383947774, 2558051856843263110, 2558051728573286890, 3143519447390566338, 2820324978261020086, 2837275015625383358, 2675145370005224042, 3404974283854706930, 3021183693703644102, 3165263303382081542, 2841752166474899462, 2265018614928065454, 2543670236145172486, 2183892739214524422, 261208663485761258, 1, 2552119287437942790, 1859291708565569542, 2137375060223019554] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix248 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2803529291741536262, 3324280444968886278, 3653997182199010294, 2380261170620669166, 1775314764768821246, 1945562548810525666, 0, 0, 1956949670022356742, 1316303981589450750, 1441159849687084438, 0, 1972585145696623282, 1478077204963761214, 2287836103235578394, 1900526577736776674, 0, 2658877737425590042, 9, 0, 2648125227148446170, 17, 3413736181356750762, 3942104259121394270, 3301409066995153630, 4248211148152645354, 0, 942848500215173118, 896224878140182422, 0, 0, 3700007054656665070, 0, 0, 0, 0, 8883732582844034, 0, 1125521671460323518, 7243039341849586, 402900639209868374, 1892896699872406678] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add v.v) T1_7 T2_5 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix290 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix291 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix293 = some suffix295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix295
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix295 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([617001556727557862, 0, 2467980419478554794, 2341880411956086810, 0, 3431751383922230054, 3473181308859236582, 3407029118273691654] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_7 T2_5 T3_8 T4_5 v

theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_6 ([1966237756774423726] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_7 ([393980843934449662] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_8 ([5373852530044430] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix306 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_9 ([0, 445865105090686254, 1216693175736797626, 5426662660304182, 41803427993902222, 510406489180473474, 6539196645567042, 1441159747161451558, 0, 2684153630702529106, 1801448034599775294, 2594082144969304586, 1161936819313528246, 1252009489920642166, 17, 17, 17, 1945562583672933470, 2288215635929770946, 2476987678736100422, 517922063834131982, 0, 193662863808217070, 4995164903714574, 5426396171288014, 6406254389206206, 17, 950266756795346646, 932252418272972430, 5161281672953750, 932843253574078062, 1711375587213250078, 680385158664925182, 238699411467709910, 0, 13, 869889617042656074, 519184990401907250, 2540038177067961122, 1612296499135966398, 1103390145187876150, 13, 2368901657121479846, 2197765386827865366, 5584692500131022, 0, 6081516491664378, 21, 6503604654148290, 76568798486425494, 5799075793325510, 5337977062878662, 564141820769160486, 6521251781627102, 204355228221336590, 1233994430522535670, 77263646097043454, 490945031001468926, 5843726037904942, 2314858460654554198, 1243001740750827174, 1639318713392418454, 1937137175469456590, 50076155152969710, 752883987006705326] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.l suffix372 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.l ([0, 2191418470500656642, 1876439527655720162, 2498520675252888278] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.r suffix376 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.l suffix376 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.l ([1677884503821924562] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.r suffix377 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.l suffix378 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.l ([0, 1498366063801983958, 2291645707061002518] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.r suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.l suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.l ([43518665940195210] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.r suffix382 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.r ([1858855398970283226] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.l suffix383 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.l ([0, 3315291437659653810, 3888774711573529030, 2315668241343187122, 3405618090291467442, 3117638829512992234, 3681899400018927926, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 2981998677046827522, 287, 287, 287, 287, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 17, 4328047200452240514, 2990397970667313506, 0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 3125506325917894922, 4085530119736689638, 0, 287, 287, 1155, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 287, 287, 1155, 287, 1155, 287, 287, 287, 287, 287, 1155, 1155, 1155, 287, 287, 1155, 287, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 287, 287, 283, 283, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 287, 287, 2757667517887957106, 3227211664279160066, 17, 3806078243368708170, 4094809997589296714, 2954369848661076794, 0, 3942378103003199002, 4069648772144968478, 287, 287, 287, 287, 1155, 1155, 287, 287, 287, 287, 3968471482018830482, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.r suffix541 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.r ([0, 3174042627740434974, 3120210757487812838, 0, 1155, 1155, 1155, 4195361976166703110, 0, 1155, 1155, 3138954712027070534, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 1155, 283, 1155, 1155, 287, 287, 287, 1155, 1155, 1155, 287, 1155, 287, 287, 3548078573907132422, 4087451952484844342] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.l suffix578 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.l ([0, 1005977474984246042, 2020615055727621826, 358223456887634982, 1381376020589385898, 213766573938989698, 1776203237305533974, 7206706568035146, 899750517003737138, 2310353829569850386, 0, 1155, 1155, 2230203464674179474, 5, 1155, 1155, 2454943297991342810, 2815626911839943006, 2569280931469305658, 9, 1043377152717748482, 9, 1155, 1155, 2886814259155540970, 3301606979104930334, 266369638391087102, 1069597834065476514, 0, 1155, 1155, 5573667664289478, 78612025353174070, 287, 287, 5921242095328710, 6783241394518922, 1155, 1155, 17, 1155, 1155, 287, 347081911315759102, 1155, 1828468684132003334, 1155, 437268982248087550, 5948281901268574, 1648324896572067398, 287, 59177805613858814, 6388224016309486, 1155, 1155, 17, 1950066005329374522, 1155, 287, 1076366602077048758, 1155, 0, 1155, 1155, 1825038068453734746, 1184056994315629906, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 1155, 1155, 2130883165680564782, 2586234584727242866, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 283, 1155, 283, 5816409619340910, 0, 5, 5, 377116177488410858, 783034008580650690, 249968108230409210, 5, 115018534957874074, 283, 97267916101122906, 5, 602349244036151586, 9, 467360079813802178, 963547849767777794, 350239783684929866, 5, 258702903160601886, 2405966647257987810, 96810909820779670, 1969315610261191382, 115238522838842322, 521266322210814330, 2019252498827193050, 9, 1677287116820171346, 2326789998514743050, 862732863893855082, 9, 2224785995635887446, 2820334629052492474, 1162340549155618814, 1776435187013671950, 1891520164216704518, 0, 3397891148022605402, 9, 2047557823661582250, 9, 287, 287, 2054551348975036974, 287, 1155, 1155, 1981591499843981014, 3252204358149282370, 287, 287, 1783433661356461894, 1155, 3645536351397123626, 287, 9, 9, 3851114240601586066, 3960568423205303858, 3152941948580150250, 3126332855411358266, 581789914210910206, 0, 9, 773799063450343530, 9, 9, 9, 231057370514456510, 9, 6264614689947382, 2347429279173360506, 124184445342186646, 629533380450449786, 9, 1068416481373270014, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.r suffix750 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.r ([0, 9, 2345635013635126238, 1769244174809658898, 3842781963664488122, 1858981099778996170, 0, 1155, 2616589476619645310, 5, 5, 287, 2562546315518046542, 1670833039669400390, 2085164342817731230, 1155, 1155, 1155, 1968070305905308454, 283, 283, 283, 283, 2877385371135025766, 9, 287, 287, 287, 9, 1155, 3120685192460100030, 3351771110344489022, 9, 283, 1155, 283, 283, 2931427931008954886, 0, 5, 5, 5, 5, 283, 283, 5, 9, 9, 1319235085450343962, 283, 1796933665934668810, 5, 5, 2237908223010526442, 9, 9, 0, 287, 9, 9, 4081148284820891474, 9, 287, 3494185465599066622, 1627, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_8_5_10_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix828 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l ([2919885066355336474] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_8_5_10_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix829 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r ([3492976914381398142] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_8_5_10_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix830 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_8_5_10_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix847 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_8_5_10_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_8_5_10_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r ([3290517147131207686] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_8_5_10_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix874 = some suffix880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix880
  | decide +kernel

theorem ok_root_8_5_10_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix880 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_8_5_10_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l ([3170542786173433986] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_8_5_10_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix895 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 183, 183, 287, 183, 183, 183, 183, 183, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_8_5_10_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix920 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_8_5_10_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix953 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 283, 283, 287, 183, 283, 283, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 283, 287, 287, 287, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_8_5_10_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l ([3053889146633770906] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_8_5_10_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix987 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r ([0, 287, 287, 287, 287, 183, 183, 183, 183, 287, 183, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_5_10_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1003 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_8_5_10_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1030 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 183, 287, 283, 287, 183, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_5_10_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_5_10_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_5_10_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l ([2559843386095118258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_8_5_10_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r ([3083254900668769346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_5_10_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_5_10_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_5_10_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_8_5_10_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r ([2912258852702741406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_8_5_10_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l ([3661795930987903258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_8_5_10_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r ([4032107048589309370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_8_5_10_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l ([2864570835703372498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_8_5_10_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1070 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_8_5_10_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_8_5_10_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1098 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r ([3996394911069910290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_8_5_10_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1099 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l ([2684954616332261890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_8_5_10_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1100 = some suffix1120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1120
  | decide +kernel

theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.l suffix827 = some suffix1120 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.l suffix828 = some suffix1120
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_8_5_10_b12_b0
            · exact ok_root_8_5_10_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
            · exact ok_root_8_5_10_b12_b2
            · exact ok_root_8_5_10_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_8_5_10_b12_b4
            · exact ok_root_8_5_10_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
            · exact ok_root_8_5_10_b12_b6
            · exact ok_root_8_5_10_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_8_5_10_b12_b8
            · exact ok_root_8_5_10_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_8_5_10_b12_b10
            · exact ok_root_8_5_10_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_8_5_10_b12_b12
            · exact ok_root_8_5_10_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_8_5_10_b12_b14
            · exact ok_root_8_5_10_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_8_5_10_b12_b16
            · exact ok_root_8_5_10_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_8_5_10_b12_b18
            · exact ok_root_8_5_10_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_8_5_10_b12_b20
            · exact ok_root_8_5_10_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_8_5_10_b12_b22
            · exact ok_root_8_5_10_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
            · exact ok_root_8_5_10_b12_b24
            · exact ok_root_8_5_10_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_8_5_10_b12_b26
            · exact ok_root_8_5_10_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
            · exact ok_root_8_5_10_b12_b28
            · exact ok_root_8_5_10_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_8_5_10_b12_b30
            · exact ok_root_8_5_10_b12_b31

theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.r suffix1120 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.r ([0, 3453041853138370566, 2958169243786969094, 2723902838691758086, 3943353834030956550, 3637671394983960582, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 283, 283, 183, 183, 283, 283, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 283, 287, 287, 287, 283, 283, 3354379852758548486, 3718314478749982726, 1, 0, 287, 287, 287, 287, 287, 287, 287, 287, 183, 183, 283, 283, 183, 183, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 283, 287, 287, 287, 287, 287, 3165167096114216966, 3381217758310892022, 3453557222495862790, 4429514530657653246, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 4007429040949051486, 4402668854992744782, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 3863287447850311686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_8_5_10_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.l suffix1247 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.l ([6979077788793146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_8_5_10_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.r suffix1248 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.r ([1098006641178490050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_8_5_10_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.l suffix1249 = some suffix1250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.l ([7294685252360762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1250
  | decide +kernel

theorem ok_root_8_5_10_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.r suffix1250 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.r ([116476248917538730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_8_5_10_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.l suffix1251 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.l ([7189969872402506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_8_5_10_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.r suffix1252 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.r ([143833390984696534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_5_10_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.l suffix1253 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.l ([7338666128259458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_8_5_10_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.r suffix1254 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.r ([8196353141929794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
