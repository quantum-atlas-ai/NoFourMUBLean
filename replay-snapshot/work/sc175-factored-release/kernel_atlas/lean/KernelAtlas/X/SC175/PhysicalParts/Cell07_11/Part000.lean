import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_11.v).add v.v) T1_7 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([6733149909379754, 700336137259146966, 2002448175731748102, 1642037060089629734, 358519962433297654, 7196293281020730, 1876269012183269374, 2119409824522218902, 13, 1452973836637174514, 70667818483129042, 2011007972746248190, 1310543504985147322, 2472049592147445698, 1044700933243541930, 1778787328773331154, 1480653736819825274, 1958035091196221810, 584152512613850150, 1372194100127734370, 7076162724363226, 187405158215490354] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix22 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2666139178737331982, 2613243370602294686, 5576506325061158, 500638428909595950, 0, 2395922295009009374, 2812621119718739214, 0, 2612831069483216894, 2046253234260938750, 0, 1533422903015931182, 5, 2359892777421004462, 2288062100019970046, 2027637491464403834, 1, 1577844220422082558, 916018092444516350, 0, 5, 0, 0, 1444186539347908890, 2604615509805980234, 0, 1795195768626214682, 5, 2057164271841604738, 5, 2425865705534887322, 1857919571066498294, 818089570779266294, 1732540061078206658, 1966313875645135514, 0, 5, 2056817521943638750, 872283926897359170, 971876647500248834, 619924663505515510, 0, 0, 8829356592916210, 0, 1489959771460082090, 0, 0, 6705979837549742, 1822588873297894162, 5, 293841868785340414, 6301341741796870, 528781527552057142, 1123379738212048174] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add v.v) T1_7 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix77 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2585073823890140622, 2666490678743265278, 418843164876967790] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix80 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2801246082437614694, 2729188582205656454] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix82 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 2990396185486585414, 2630750132434726910, 3071461545747644166, 0, 0, 2855289174735940814, 17, 2747202663194286930, 17, 2522022862054043590, 0, 1, 1937302492721164286, 2909332397072547750, 2747203230539230862, 1, 1, 1, 1, 2125987560205664254, 2936353882682076662, 2846282267127926102, 2972381742560464878, 2801650408919481790, 0, 2594397389603207514, 1983117268224547634] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_11 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix110 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([0, 3405411819393363398, 2919678368399216566, 3404990899703652350, 3626769898728308246] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.l suffix116 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.l ([0, 3733761176481443318, 3652424132449098490, 2941972065805285938, 3643418406940466230, 3733489410594736994, 4021864008304740854] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.r suffix123 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.r ([0, 3563180530553844566, 5, 3690436774561050638, 5, 4607540346949808150, 3941571169546661918, 2554021288217672474, 5, 2572488003289086318, 0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 3247101238767512158, 3189013634277701098, 0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 17, 883, 883, 883, 0, 883, 883, 883, 883, 355, 355, 883, 883, 883, 883, 883, 883, 355, 355, 883, 883, 883, 883, 883, 883, 3092056200842310126, 5, 3978069647252517038, 3298475425080013206] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.l suffix196 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.l ([0, 13, 3780675138264187954, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.r suffix200 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.r ([0, 3502094230002085894, 3218297848583663622, 4005565706890539014, 3636350367282204678, 3510803186542899206, 2903484760715498142, 2669430079045497126, 13, 2813786602004353278, 0, 883, 883, 883, 883, 355, 4177071576957075462, 355, 883, 883, 883, 883, 883, 355, 4132342937443246166, 355, 883, 883, 883, 4014872024805408774, 883, 13, 883, 0, 883, 883, 883, 883, 355, 355, 355, 355, 883, 883, 883, 355, 355, 355, 355, 355, 883, 883, 883, 883, 883, 883, 883, 355, 3443670425868820894, 3308624490169561094, 5, 3636912436985532422, 3308194352626216966, 3245539288610770950] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.l suffix264 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.l ([0, 17, 4039735397454219426] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.r suffix267 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.r ([0, 17, 17, 4012714219830216266, 4003707569241969606, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.l suffix276 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.l ([4535393260215887658] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.r suffix277 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.r ([0, 4607795408493256862, 4184747812014215174, 3852391191315169286, 4512611893754394026, 4202867625924464646, 4366028946872524806, 3789657103643275270, 4327966031228839306, 4345980867050005278, 4608023832553103974, 4500008333459750918, 4176386249624645638, 3717248386583867398, 3771958939415040006, 3501734744955351046, 3825352258677231622] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.l suffix294 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.l ([0, 2406339015428890622, 2531863023681097674, 2429146648059739222, 3197746572964347902, 3472280210864222090, 3405935531312651582, 0, 13, 3053955125701856654, 13, 163, 3689052460875258714, 163, 163, 163, 13, 163, 163, 163, 163, 163, 163, 163, 3351267467668499562, 13, 4607267943684056650, 4608476105720652542, 13, 13, 13, 3670785546435677750, 13, 163, 1, 2104905555719729150, 13, 2379054672691732478, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3238682458248200190, 1, 1, 13, 0, 13, 163, 163, 163, 163, 163, 163, 1, 1, 163, 1, 163, 163, 163, 13, 13, 13, 3310946176700559286, 13, 163, 1, 13, 1, 2915197023569858558, 13, 163, 2640178113018322550, 13, 3481288922164825090, 3977980300300510954, 1452253630037176318, 2495695452001390590, 2812128538786671734] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.r suffix385 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.r ([0, 1995970551943790150, 1434583827799292162, 1947094361686580314, 0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 2837273444460690986, 2226048143269189946, 0, 883, 883, 163, 883, 163, 883, 163, 163, 163, 883, 163, 163, 163, 163, 163, 163, 883, 883, 883, 883, 3670438590308453322, 883, 3720254773974821558, 883, 2828986249719303706, 883, 2716985597707582486, 883, 3517315803185335950, 883, 163, 163, 0, 883, 883, 883, 883, 883, 883, 883, 355, 883, 883, 883, 883, 883, 883, 163, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 268370971963838462, 655865789852122090, 8440226505801166, 134428018473958050, 0, 1, 1, 2153834252443095038, 565231624739638838, 1, 1694250511062412790, 2563261892595097598, 1352205551901470390, 1, 1, 1, 1, 1, 1, 1, 2509411558123565054, 1173199754615823146, 2986340403230519294, 1910779105447455554, 1, 1, 1, 1141147294153444798, 1398080617281944522, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 7699167843839622, 163, 163, 163, 163, 163, 163, 2496172875794898846, 2158359279407464198, 13, 883, 3067558449831608318, 2711620495073083326, 163, 163, 2217473311069327358, 7905806765874478, 13, 8749047052770034, 2653922501749317630, 2338565236299612158, 163, 163, 0, 883, 883, 163, 883, 163, 883, 163, 163, 7813868452691150, 494079534362352338, 163, 883, 163, 934948779016264338, 163, 163, 883, 883, 883, 883, 1740662035038459866, 883, 163, 883, 494158510221146778, 5, 8679390288247154, 883, 1087956757008136778, 1290697844947605746, 163, 1070513700818638842, 2163726364480370858, 5, 2582053599055968986, 5, 3377706987839027466, 2685511813176489666, 3508911200765213378, 2748234924308822270, 844708294902398542, 1107133576819767698, 1264426819017242506, 2072604277636070918, 1965481187614366106, 2933127592485363122, 2311825405721443142] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.l suffix586 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.l ([0, 0, 163, 163, 163, 163, 163, 163, 163, 163, 13, 163, 13, 2362709758484916866, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.r suffix603 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.r ([0, 2156199483697862074, 1715216619015238690, 13, 2120540122418475926, 0, 163, 163, 163, 883, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 883, 883, 883, 883, 883, 13, 883, 883, 883, 883, 163, 163, 163, 163, 0, 883, 883, 883, 883, 163, 355, 163, 355, 163, 883, 163, 883, 163, 163, 163, 163, 883, 883, 883, 883, 883, 883, 883, 355, 883, 883, 883, 883, 163, 883, 163, 883, 2858466356937516090, 0, 883, 883, 883, 883, 355, 355, 355, 355, 883, 883, 883, 883, 163, 163, 163, 355, 883, 883, 883, 883, 883, 355, 13, 883, 883, 883, 13, 883, 163, 883, 883, 883, 1255840197894834426, 423316818493437938, 13, 1274215235975542346, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 0, 163, 883, 163, 883, 163, 163, 163, 163, 163, 883, 163, 163, 163, 163, 163, 163, 883, 883, 883, 883, 163, 163, 163, 163, 883, 883, 163, 883, 163, 163, 163, 163, 2201209092044179146, 0, 163, 883, 13, 883, 163, 163, 163, 163, 163, 883, 13, 981780559220151922, 163, 163, 163, 163, 883, 883, 883, 163, 163, 163, 883, 13, 883, 163, 163, 163, 163, 13, 2345386590123061870, 13, 3253072283253102698, 0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 13, 3011822260735242246, 13, 1544159186638599442, 2708787638805224078, 0, 883, 883, 883, 883, 883, 883, 883, 883, 1134587226596832498, 883, 13, 883, 1615988979423769642, 883, 163, 883, 5, 883, 13, 883, 2093115530654249662, 5, 13, 5, 13, 2417883327781400966] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.l suffix857 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.l ([0, 3377706578529844718, 3278627712512617614, 3688779575782808902, 0, 3778729178715659130, 163, 163, 163, 17, 3904935375528794786, 163, 163, 163, 163, 163, 3432092967941184638, 163, 163, 163, 17, 4607619530059015546, 17, 3787780169498893274, 3904627863781497482, 3932510242767755754, 163, 17, 4013065498060135050, 163, 17, 3688454850149907702, 3625404712599853930, 2972725548033253334, 2864314207657558014, 3036417284974321262, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2685128636608028182, 163, 163, 163, 3144284340498734414, 4003911348527878142, 13, 163, 3396099243625159910, 3544340194100812942, 3464066096431111130, 163, 2595254169749167750, 3410192987934986238, 13, 163, 2946117444025982430, 3044686926016683702, 2991535555294010606, 163, 3296642025734037166, 3188555926173523366, 3270165287810375078, 3449764284303793646, 17, 4363994020739491922, 3904627717480720706, 3197562807148334606, 3760977181577060038, 4441156169148890546, 3368699807912856670, 3850584007322377662, 3787534032729660330] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_2_3_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix940 = some suffix941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l ([3170541758645726010] ++ tail) = some tail from by
      intro tail
      rfl) suffix941
  | decide +kernel

theorem ok_root_2_3_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix941 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r ([3044441581914503642] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_2_3_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix942 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 17, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 17, 17, 4607637507983622958, 883, 17, 17, 17, 17, 3837072124094274794, 3467777396700601394, 163, 163, 17, 17, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_2_3_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix975 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r ([0, 883, 883, 163, 355, 17, 17, 163, 355, 163, 883, 163, 163, 163, 17, 163, 163, 883, 883, 883, 883, 17, 17, 355, 3198302857887225138, 883, 163, 883, 17, 17, 163, 3473136681337484054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_3_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix1007 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_2_3_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix1008 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_2_3_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix1009 = some suffix1010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l ([3580369050680060378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1010
  | decide +kernel

theorem ok_root_2_3_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix1010 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r ([3526326313766160442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_2_3_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix1011 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l ([2576066929460113206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_2_3_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix1012 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r ([2171552460050385998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_2_3_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix1013 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_2_3_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix1046 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r ([0, 163, 1857298653714282778, 163, 163, 163, 2351916596579010930, 163, 163, 163, 1344240079785204370, 163, 163, 163, 163, 163, 163, 2361253297135163386, 2172612028483000114, 163, 163, 3107668413601888362, 2631275889579898714, 163, 163, 1668156274047531586, 1695529492194580690, 163, 163, 163, 2109271637507602666, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_2_3_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix1079 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l ([3071462717326191822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_2_3_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix1080 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r ([2909333670729100310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_2_3_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix1081 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 17, 17, 163, 163, 163, 163, 163, 163, 3224585114009140486, 163, 163, 163, 17, 17, 163, 163, 17, 17, 163, 163, 167, 163, 163, 163, 3404729038815419322, 3323664554148588282, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_2_3_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix1114 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r ([0, 163, 17, 163, 163, 17, 17, 163, 163, 163, 2288532259498208082, 163, 163, 2990398602084895730, 2792372502622595922, 163, 163, 17, 17, 163, 163, 17, 163, 17, 2954422924278631098, 2576929503719696682, 163, 163, 17, 17, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_2_3_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_2_3_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix1147 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_2_3_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix1148 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l ([4400022073174854070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_2_3_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix1149 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r ([3563348505764295486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_3_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix1150 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_3_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix1150 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_3_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l ([3922642493210011442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_2_3_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_2_3_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l ([3053448291986885766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_2_3_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix1153 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r ([2631060041703381442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_2_3_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix1154 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l ([0, 4120798333117066930, 3710971247689895390, 3954754215073828074, 3792338905282378978, 3787534916537460938, 3733492273957766914, 4607305909309254766, 163, 3671010180615798782, 3396101783175331838, 3572423235485105774, 163, 3368700335682325386, 3206571512130267618, 163, 163, 4139454576241073118, 3954657663689685890, 4607611428279993038, 4526696759992070150, 2775522649684235898, 3797585624600677682, 3711779736628731250, 3706471027467228778, 4607639851157839198, 4607274911436561818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_2_3_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix1181 = some suffix1206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r ([0, 2712656998624425346, 5, 3139696024436603690, 883, 3378191928082896290, 2865568460110976410, 3626320409558774422, 2964981620030829446, 2073524031997810666, 1983759769562281802, 2865284146815565086, 1930120893665506754, 2658178783037880314, 2379540254269290306, 163, 2379865469193270706, 2965535022867542550, 5, 3572721000443277686, 3091249273631666806, 2452388642300097486, 5, 3082083856220681022, 2668148505939276774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1206
  | decide +kernel

theorem ok_root_2_3_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix1206 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l ([3305649807436966706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_2_3_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix1207 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_2_3_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix1207 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l ([0, 17, 17, 4165836907941840794, 4138815755974329810, 17, 17, 3526326245607590578, 3449765514893617538, 167, 163, 17, 17, 167, 167, 4562154094901273262, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_3_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix1227 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r ([3706470606795306786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.r suffix939 = some suffix1228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.r suffix940 = some suffix1228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_2_3_2_b13_b0
            · exact ok_root_2_3_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_2_3_2_b13_b2
            · exact ok_root_2_3_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
            · exact ok_root_2_3_2_b13_b4
            · exact ok_root_2_3_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
            · exact ok_root_2_3_2_b13_b6
            · exact ok_root_2_3_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_2_3_2_b13_b8
            · exact ok_root_2_3_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_3_2_b13_b10
            · exact ok_root_2_3_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
            · exact ok_root_2_3_2_b13_b12
            · exact ok_root_2_3_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_2_3_2_b13_b14
            · exact ok_root_2_3_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_2_3_2_b13_b16
            · exact ok_root_2_3_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_2_3_2_b13_b18
            · exact ok_root_2_3_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_3_2_b13_b20
            · exact ok_root_2_3_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_2_3_2_b13_b22
            · exact ok_root_2_3_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
            · exact ok_root_2_3_2_b13_b24
            · exact ok_root_2_3_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
            · exact ok_root_2_3_2_b13_b26
            · exact ok_root_2_3_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_2_3_2_b13_b28
            · exact ok_root_2_3_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_3_2_b13_b30
            · exact ok_root_2_3_2_b13_b31

theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_2.l suffix1228 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_2.l ([0, 3725796941440064194, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 4608520163612361494, 13, 4607786518580286770, 4581507422129251166, 13, 163, 163, 4031712536922675410, 163, 163, 3609723070620083754, 3806119491109133234, 4273922261045664370, 4086023545137305514, 3235238704742145294, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 3029040193531504818, 3333734025343802534, 3581018700238560382, 3500942467035831186, 3609011231564053018, 4554608179058729894, 13, 4607531259832682018, 4608836273130267302, 3861146194007046798, 13, 4607539613904050482, 4158783993226397058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_3_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l suffix1304 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_2_3_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r suffix1337 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 355, 163, 355, 163, 355, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 355, 355, 355, 355, 355, 355, 163, 355, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_2_3_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l suffix1370 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l ([0, 163, 163, 13, 355, 163, 163, 4051084716329739006, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 3709233768287903750, 13, 4546208176636329990, 163, 13, 3934246546868723718, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_2_3_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r suffix1402 = some suffix1435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r ([0, 163, 355, 355, 355, 163, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 355, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1435
  | decide +kernel

theorem ok_root_2_3_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l suffix1435 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 17, 355, 4373002070987880418, 163, 163, 163, 163, 163, 163, 163, 163, 163, 4607233205921408314, 17, 4607892225997104014, 163, 17, 21, 4607365215805948886, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_2_3_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r suffix1467 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 355, 163, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 355, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_2_3_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l suffix1500 = some suffix1532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l ([0, 163, 163, 4248566410656252970, 355, 4607505327288964738, 355, 4410032472038577522, 355, 163, 163, 163, 163, 163, 163, 163, 163, 4608529242930209278, 355, 4609135469209215134, 355, 4607927324645819342, 355, 4608511860929446150, 163, 163, 163, 163, 163, 163, 4518571350785500014, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1532
  | decide +kernel

theorem ok_root_2_3_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r suffix1532 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_2_3_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l suffix1565 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_2_3_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r suffix1598 = some suffix1631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1631
  | decide +kernel

theorem ok_root_2_3_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l suffix1631 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_11
