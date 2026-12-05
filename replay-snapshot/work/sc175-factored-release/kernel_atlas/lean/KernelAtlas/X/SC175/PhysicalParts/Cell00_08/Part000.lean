import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_8.v).add v.v) T1_0 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1552265616977567462, 1088183697243054078, 2570095354921902078, 2146484327818473470, 0, 0, 0, 3362913495821838162, 682963854935935866, 6872002692139874, 0, 0, 763888203066272346, 7672524142198494, 637851119367766014] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix15 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 1381287357793279998, 0, 3029189726042349558, 1, 2344731810283397054, 3073918065109803006, 0, 5, 2822129696216153822, 1741389523655032830, 2596721016429538958, 1867657799564337150, 1318495472948273150, 2704939348831059798, 2371848898232987198, 2434425614258675422, 2002466618721992702, 0, 0, 0, 3064981028383067390, 3091853092574399750, 2884854635407535214, 3289686115757572094, 2920751491508313822, 4607917329929513570, 4275455370095610506, 4607426419462947970, 4608200088858715022, 3744279605979103238, 0, 0, 2957831422235747650, 7582772779248242, 21, 6952008860658058, 0, 0, 7407448078305682] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix55 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3254089030802923518, 0, 3074551409702608582, 2237015112579817174, 1661094968061599534, 2993354631754776574, 0, 2183150712808091006, 1886344146354317898, 2885056945530448674, 13, 2336765681347272134, 1904991863833557194, 3056308080546138810, 2795503922798569506, 1579454392124317126, 1044383243853372330, 2615025686599360062, 2282300274121833122, 5, 1345984299656026546, 2768262826882506102, 2372856052221073730, 2300369470796864426, 0, 5, 0, 2634092059262196730, 2148213447925077602, 3389741578688408074, 3029994568790312522, 5, 5, 2894258926356798290, 2580136671550904010, 5, 2778023333764011178, 2578558901133778206, 0, 5, 5, 1822684334755158482, 5, 0, 5, 0, 1598774224863929926, 2778717275581535522, 2336218094998919090, 0, 0, 3191178575039524094, 3254009067396664646, 0, 13, 3263139411786885594, 13, 3136950661709007802, 2912166504677722530, 13, 3344160225091693410, 3038416827976345746, 3465528716394580586, 13, 3379810789892934686, 3226908304829360994, 0, 4473631379690938366, 0, 3465827783247292730, 3254536833096492794, 3736017373255129794, 3308826319912306394, 3699689508763904450, 3443441727076034394, 4609759698898590074, 3881122122689319830, 3754260470293284218, 3416068285389359714, 3352728332851486390, 3272137910396132990, 3834137791064456710, 3546364811653794902, 3334723653651668014, 0, 3001685988549335882, 2831393147341248490, 4275719253476351086, 3664162090182866858, 5, 2948364270779242010, 4329701735212784186, 4096551970268452090, 5, 5, 2947792275649861874, 5, 4518232039173922358, 4284761637170698882, 0, 2390549393579717846, 3530817764884316694, 3389336958837696514, 2894398397329505114, 3425973868601283802, 4321467733814146234, 4255906346439191282, 0, 4356238688969345386, 0, 3825007446877415842, 4140225001586432498, 4607593262459027830, 4608547363204399174, 3949662129780770714, 4607259465707259650, 3627256273174233094, 3233591106825152058, 294081860240143818, 0, 17, 881832363367206918, 7583210438379858, 0, 0, 69256035343448194, 5523445973596738, 0, 1855896459391298034, 3062455868402076982, 0, 0, 21, 0, 816835894180711430, 7761594564881274] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix193 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 3336008449732384554, 0, 0, 0, 0, 4231537728615109198, 4608793688611591258, 0, 3475417282192580614, 3547238232767082502, 3771819564297527302, 0, 0, 3172451693382273474, 3878815059675160582, 3986314599428736586, 0, 3481288751948137430, 3161533410123081202, 0, 2882310705165117090, 2173903986920353798, 8061790122022834, 0, 0, 1235406708495349106, 2765217509588440242, 7170862603900658, 613081974155769378, 2306659603695269610, 0, 2513105345135827082, 2531030950392850898, 2855289900061915426, 0, 7293449920354898, 0, 601348666157185738, 1578444629256436146, 15458527904210038, 21, 0, 1060556961603452030, 0, 1730925357062613770, 1353308765791497130, 2244247470184802954, 1893511829383768986, 1622078301528013974, 2576067263709523070, 1105294281556274326, 2000679505461185742, 0, 1829986896549120818, 2783232623138131046, 1785064871527550062, 2378840896153808070, 0, 376484833036123422, 0, 1560359763217976438, 2118339975621241958, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix257 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2948391257962106886, 2930517493635485702, 5, 5, 0, 0, 7626237404437226, 0, 5, 1695335595895622750, 0, 2576717641573112810, 2163173593036106918, 2576884793109826854, 0, 0, 0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix276 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3443813285994541830, 9, 9, 3690702428667422938, 4114348725615478290, 3825432520496228282, 4608725124393403214] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix283 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 1625471710830532890, 17, 1886168223848598242, 2733320536040938026, 2516443473638656722, 0, 3245514027462100962, 0, 3827468301762568198, 0, 4197352069794767678, 3872934266084304178, 3953885371593023870, 3575257324113896530, 4089186943515328518, 3728810694232695478, 4115945156368843526, 3575161073896154442, 0, 3201616652788426114, 4113882223447918562, 4607567808164201382, 0, 0, 4251395291713258150, 3837063756292990090, 3557840708928210018, 4044062968794957258, 3854788786246320134, 3512805132912189854, 3647500204696461318, 3048934603946451270, 4503597987058913574, 3854903366309872550, 3620892391702053614, 0, 3202055912246650546, 2661624485277197490, 1598775309101548786, 3102467727896634906, 2418431076127892906, 3483536553750948170, 4473093033019942874, 4291937971690972298, 4094861585567195142, 0, 0, 1261005092344068342] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add v.v) T1_0 T2_8 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix332 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([1859711247096748466, 1490687352091208450, 2255349044133866098] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix335 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([3021620688172817034, 2867552720700910194, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix338 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([3710214240464804306, 3547490711627217442, 3119112185336769082] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([3835122953453930842] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([4167747211152312226] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add T4_9.v).add v.v) T1_0 T2_8 T3_7 T4_9 v

theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix344 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([0, 4359481725991932694, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_7_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_9.l T5_6.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_9.l T5_6.l ([4161322615704651034] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_7_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_9.l T5_6.r suffix350 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_7_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_9.r T5_6.l suffix350 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_9.r T5_6.l ([0, 3647913026941772702, 3846071771582874246, 3665927460003791686, 4026215447657792414, 3810042201654445154, 4026215919508767614, 4314446038171653266] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_9.r T5_6.r suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_9.r T5_6.r ([3972170933398980194] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_9.l T5_6.l suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_9.l T5_6.r suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_9.r T5_6.l suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_9.r T5_6.l ([4611672898796353250] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_7_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_9.r T5_6.r suffix360 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_9.r T5_6.r ([3692270003100149874] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_9.l T5_6.l suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_9.l T5_6.r suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_9.r T5_6.l suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_9.r T5_6.r suffix361 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_9.r T5_6.r ([4053052069057603402] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_9.l T5_6.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_9.l T5_6.r suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_9.r T5_6.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_9.r T5_6.r suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_9.l T5_6.l suffix362 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_9.l T5_6.l ([0, 3557841377899889006, 3954157595444896230] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_7_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.l T4_9.l T5_6.r suffix365 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.l T4_9.l T5_6.r ([0, 3346171817406325398, 3084962635275424742, 3584861760306250662] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_7_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_9.r T5_6.l suffix369 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_9.r T5_6.l ([0, 3755999924905304478, 3584862812572533374, 3774014375138804022, 3575855665050214934, 21, 3810042304515924854, 4035222887414088222, 3783020801450517278, 3900036085247173358, 4242389251470328214, 3990187320058438230, 4395510968593220526, 21, 4440547085360595798, 3701956952765693966, 3521812641169768718, 3620777853481730054, 3476776705218453662, 4125295120253599790, 0, 1203, 3193050083254157694, 1203, 21, 1203, 1203, 1203, 1203, 3148014138562076934, 1203, 1203, 1203, 1203, 1203, 21, 487, 1203, 4026172042743873542, 0, 139, 1203, 139, 139, 139, 139, 139, 139, 3575856506670506270, 3355179850093699470, 139, 151, 139, 1203, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3521813362715312286, 151, 139, 139, 139, 139, 139, 139, 3900053900771664254, 4188311112138498054, 3945151564328247518, 4539512185400214014, 4611288966430855518, 0, 487, 151, 151, 21, 21, 151, 151, 21, 21, 487, 151, 151, 487, 139, 139, 487, 151, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_7_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.l T4_9.r T5_6.r suffix466 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.l T4_9.r T5_6.r ([0, 3373193269267252094, 3102976905069888674, 3310142917626594078, 2985883349327668298, 3503796967231268018, 3148012004031071770, 4178570801657415782, 2994889702826231250, 3611743784257381358, 9, 3683942167381861190, 3346171808748897362, 4008200799344575690, 3584861845995374090, 3999193711985255538, 3503797147426710970, 3283121500091867702, 2985883529531954054, 3193049567866872270, 2832761202540581678, 0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 1203, 1203, 1203, 487, 3003896961976014074, 0, 1203, 1203, 151, 1203, 1203, 1203, 139, 1203, 487, 487, 151, 151, 1203, 1203, 139, 1203, 1203, 1203, 139, 151, 139, 1203, 139, 139, 487, 487, 151, 151, 487, 487, 139, 151, 0, 1203, 1203, 1203, 1850975913038713970, 1203, 1203, 1203, 487, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 1203, 487, 1203, 3575732776993104574, 3255941658300810222, 3611884796699189758, 3229078424621032254, 0, 487, 487, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 0, 487, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 0, 487, 487, 151, 151, 487, 487, 151, 487, 487, 487, 151, 487, 487, 487, 487, 487, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 0, 487, 487, 487, 43, 487, 1203, 487, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_7_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_9.l T5_6.l suffix682 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_9.l T5_6.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_7_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_9.l T5_6.r suffix683 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_9.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_7_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_9.r T5_6.l suffix684 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_9.r T5_6.l ([0, 4611646552784233922, 4611357652172919914, 4557638765246825826, 3997067821574081378, 4610698383265699570, 21, 4610846495281767594, 4609097053490230366, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3977219438462643526, 4589429003303001142, 4076157893186903574, 21, 21, 0, 139, 139, 21, 1203, 139, 139, 139, 21, 4003935315956866382] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_7_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_9.r T5_6.r suffix737 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_9.r T5_6.r ([0, 3503083634135836610, 3485192381087868794, 13, 13, 4611154598748477410, 3629228404007561522, 0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 2723323182352107730, 0, 139, 1203, 139, 139, 139, 139, 1203, 1203, 139, 1203, 1203, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 2973827116738833438, 2865696745447320718, 13, 0, 1203, 1203, 1203, 1203, 487, 3583528302811802018, 0, 1203, 1203, 1203, 1203, 1203, 1203, 139, 1203, 1203, 1203, 1599, 1203, 3932947348161829418, 1203, 1203, 487, 139, 487, 1203, 1203, 139, 139, 487, 487, 487, 487, 1203, 1203, 1203, 0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 1203, 487, 487, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 1203, 1203, 1203, 1203, 3904626030291771326, 2937318932972646046] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_7_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_9.l T5_6.l suffix871 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_7_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_9.l T5_6.r suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_9.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_7_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_9.r T5_6.l suffix872 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_9.r T5_6.l ([0, 4269208848122978774, 4610963579565691806] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_7_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_9.r T5_6.r suffix875 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_9.r T5_6.r ([0, 3863831486626653190, 9, 4395317695047791834, 3881906762002679266, 9, 9, 3854815697437426414, 3453950972179686406, 4259858017124992138, 3764496641191593394, 4494230113269851078, 0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 4610989915952919722, 4061602945216857490] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_7_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_9.l T5_6.l suffix917 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_7_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_9.l T5_6.r suffix917 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_7_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_9.r T5_6.l suffix917 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_9.r T5_6.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_7_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_9.r T5_6.r suffix919 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_9.r T5_6.r ([0, 4610527048191170586, 4611066869301827906, 4610121349566171666, 0, 21, 1599, 1599, 487, 487, 487, 21, 1203, 487, 21, 0, 487, 1599, 1599, 1203, 1599, 1599, 487, 487, 487, 487, 1203, 1203, 487, 487, 487, 487, 487, 487, 3940990611506601334, 3841716621735927806, 4609920504193947906] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_7_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add T4_9.v).add T5_6.v) T1_0 T2_8 T3_7 T4_9 T5_6 suffix348 = some suffix956 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_8 T3_7 T4_9 T5_6 suffix349 = some suffix956
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_7_9_6_b0
            · exact ok_root_7_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_7_9_6_b2
            · exact ok_root_7_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_9_6_b4
            · exact ok_root_7_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix360)
            · exact ok_root_7_9_6_b6
            · exact ok_root_7_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
            · exact ok_root_7_9_6_b8
            · exact ok_root_7_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
            · exact ok_root_7_9_6_b10
            · exact ok_root_7_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_7_9_6_b12
            · exact ok_root_7_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_7_9_6_b14
            · exact ok_root_7_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_7_9_6_b16
            · exact ok_root_7_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_7_9_6_b18
            · exact ok_root_7_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_7_9_6_b20
            · exact ok_root_7_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_7_9_6_b22
            · exact ok_root_7_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_7_9_6_b24
            · exact ok_root_7_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_7_9_6_b26
            · exact ok_root_7_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
            · exact ok_root_7_9_6_b28
            · exact ok_root_7_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_7_9_6_b30
            · exact ok_root_7_9_6_b31

theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix956 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_7 ([0, 3593753760165783602, 3728606739121248082, 0, 13, 2976876261356168570, 2985882614837937946, 2436444027360744602, 2517287896452978418, 2238187865017767578, 9, 2814746863783122066, 3003896995891115698, 0, 2112185073317278882, 1203, 2454459031292490826, 2283321597130683794, 487, 487, 1697853645757543714, 1203, 487, 1203, 487, 487, 2013105984493737154, 487, 487, 1203, 0, 13, 0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 1203, 1203, 13, 0, 3391057841919166202, 9, 3300695698561378010, 0, 487, 2814746949799593210, 487, 487, 487, 487, 487, 487, 487, 487, 487, 2697555824891492282, 9, 0, 3583822971453852482, 2973338933659463574, 4574545821316557506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_9_11 : run_root_7_9 T5_11 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix344 = some suffix1022 := by
  have h12 : allH [] run_root_7_9 suffix1022 = some suffix1022 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

noncomputable def run_root_7_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add T4_10.v).add v.v) T1_0 T2_8 T3_7 T4_10 v

theorem ok_root_7_10_0 : run_root_7_10 T5_0 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_10_1 : run_root_7_10 T5_1 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_10_2 : run_root_7_10 T5_2 suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_7_10_3 : run_root_7_10 T5_3 suffix1022 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_3 ([4300944382202290950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_7_10_4 : run_root_7_10 T5_4 suffix1023 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_4 ([4609269441334415366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_7_10_5 : run_root_7_10 T5_5 suffix1024 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_5 ([0, 4521611347489968878, 4097674685553055210, 4196825018842173446, 4430295121136718662, 3934908069963633722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_7_10_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_6.l suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_6.l ([4088922585432069806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_7_10_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_6.r suffix1032 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_6.r ([0, 3373193157991973854, 3003897606304302322, 17, 17, 3476775378509423914, 3030918457121654370, 3436243059419735290, 2886803329431037506, 3755999641386836982, 3382200502914835690, 3755999727545975734, 17, 3999193634977400114, 3512804329777997378, 4017208154039203082, 3436243226600343074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_7_10_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_6.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_6.l ([4206358935739036834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_7_10_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_6.r suffix1050 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_6.r ([0, 17, 3427235963487200450, 17, 17, 5, 3382200168799921666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_7_10_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_6.l suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_6.l ([4476574118912833218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_7_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_6.r suffix1058 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_6.r ([0, 3611609830052890522, 3656768971871807354, 13, 4611594446466152394, 4530397995652356050, 3818951334754830650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_7_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_6.l suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_6.l ([3962742133395298058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_7_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_6.r suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_6.r ([3810005708955940970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_7_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_6.l suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_6.l ([4305201474012452386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_7_10_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_6.r suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_6.r ([4179337637234669338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_7_10_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_6.l suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_7_10_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_6.r suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_6.r ([3872934782832744290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_7_10_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_6.l suffix1070 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_7_10_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_6.r suffix1070 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_6.r ([4188036527449708834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_10_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_6.l suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_10_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_6.r suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_6.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_7_10_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_6.l suffix1072 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_6.l ([0, 3783021634741018838, 3548834119043563958, 3792028885770043526, 3521812590233518430, 4044230164229652950, 4611462386279666558, 4035223033941594534, 3710963388308251286, 4305439740977410358, 4026216203211399670, 4044230696469930398, 4611464596434391766, 4485583219349713678, 5, 4521612154125988566, 3530600351036039174, 3427237186844778542, 1, 3328087695294603270, 3899992174541455366, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3791844279825326086, 0, 139, 139, 151, 139, 139, 139, 151, 151, 151, 139, 139, 151, 139, 139, 139, 151, 139, 139, 139, 139, 139, 151, 139, 139, 139, 139, 4107132012913197062, 3945151667642146910, 3909105381792948230, 4611297883051094286, 0, 151, 151, 151, 151, 139, 139, 139, 139, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 139, 139, 139, 139, 151, 151, 151, 151, 151, 151, 151, 151, 4611341971162681542, 4548634250098135182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_7_10_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.l suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.l ([3229078167509983950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_08
