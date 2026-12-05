import MUB6Joint.FirstArithmetic.Parts.Slab01_01.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix1294 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_11 ([0, 4210872130861820298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix34 = some suffix1296 := by
  have h12 : allH [] run_root_3_9 suffix1296 = some suffix1296 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

theorem ok_root_3_10 : run_root_3 T4_10 suffix1296 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 675536369511197314, 0, 8538218208090794, 9, 5, 1277283738652403214, 0, 2138317027139447618, 0, 9, 1461656728935627982, 3396326375211392454, 1847177674939611714, 3116497740382808642, 9, 3715476362024257786, 0, 3481289198098901530, 3850584264568793410, 3056283269021571618, 0, 2686012343711701642, 3851164695440399194, 3026479418433403178, 3535332926433368418, 3314656648014314090, 5, 3598656640343087154, 3832570810968103130, 5, 5, 4391350300141689338, 3868599436984981394, 3949663946172880994, 5, 4075765001926359066, 0, 3688455133061073298, 3760512606663928250, 3850584994482100530, 3859592064745400690, 3958671007724693714, 4012714460917430418, 3905717064250021698, 4607734575160899218, 4607268218670233578, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix18 = some suffix1344 := by
  have h12 : allH [] run_root_3 suffix1344 = some suffix1344 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_1.v).add T3_4.v).add v.v) T1_1 T2_1 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix1344 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix1344 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([2269820201068920334, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix1347 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([2882309964711583174, 8521395855620610, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix1350 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix1350 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 4609348740291285430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_1.v).add T3_4.v).add T4_9.v).add v.v) T1_1 T2_1 T3_4 T4_9 v

theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_8 : run_root_4_9 T5_8 suffix1352 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_9 : run_root_4_9 T5_9 suffix1352 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_9 ([0, 493867839408607238, 1461545260661215238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_4_9_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.l T4_9.l T5_10.l suffix1356 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.l T4_9.l T5_10.l ([0, 1, 4607207391589068822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_4_9_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.l T4_9.l T5_10.r suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.l T4_9.l T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_4_9_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.l T4_9.r T5_10.l suffix1360 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.l T4_9.r T5_10.l ([0, 1819461451882737982, 3197562550215140994, 1693360645143504626, 2864296281120090186, 2954422059799617542, 0, 3089476820557669898, 5, 3724484964212863366, 5, 3287635367295116666, 3562354600832968386, 3098484376277828882, 5, 3404728648536753674, 17, 3967679026623488638, 4075765001009546474, 3544340374365357474, 3724484093037913802, 3341678605898900802, 17, 0, 2296843557381564058, 9, 1423199054730412886, 2576066863018378754, 9, 2476987486741989290, 2585074182414902650, 9, 9, 3035433805924714018, 9, 0, 2909332689756481450, 17, 17, 17, 3080469595792631610, 17, 2945361512687487050, 17, 17, 17, 17, 17, 3215577352748377994, 17, 9, 17, 3350685461773969202, 3535332840195114962, 3224584595053152290, 17, 3206570462634862234, 17, 9, 17, 17, 3886868999033864198, 4039735938373444730, 3422743099336213634, 3643419197055911602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_4_9_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.l T4_9.r T5_10.r suffix1425 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.l T4_9.r T5_10.r ([0, 3679447924705773402, 17, 17, 17, 3994699761451009658, 3706469462767822754, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_4_9_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.r T4_9.l T5_10.l suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.r T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_4_9_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.r T4_9.l T5_10.r suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.r T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_4_9_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.r T4_9.r T5_10.l suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_4.r T4_9.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_4_9_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.r T4_9.r T5_10.r suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_4.r T4_9.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_4_9_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.l T4_9.l T5_10.l suffix1433 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.l T4_9.l T5_10.l ([3140990871985696774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

theorem ok_root_4_9_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.l T4_9.l T5_10.r suffix1434 = some suffix1435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.l T4_9.l T5_10.r ([4608138883324842374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1435
  | decide +kernel

theorem ok_root_4_9_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.l T4_9.r T5_10.l suffix1435 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.l T4_9.r T5_10.l ([0, 3742675474474852358, 0, 3994701130757955830, 4111794124119049250, 3490297466432046338, 3706469917715793506, 5, 3260614048720479410, 17, 4237895639451181230, 4255909453911901118, 3697463143729898674, 3832570818926044682, 3823564053161517998, 3431750886066504818, 3562355008879920538, 1, 4165837148158870682, 3688455674068305242, 3814556205827524226, 1, 3580369222814795274, 1, 4237894871045678178, 3823563748755088682, 3895621102182532674, 1, 1, 3661434084818470370, 0, 2089705411050308318, 2900326113380894098, 2071664160589333994, 2765217927209051962, 2819261414510568738, 2711174843232544402, 2693161295302779582, 3206570930890966338, 2585074474941678994, 3053448337611351770, 3062455811501229282, 2945362040968480330, 1, 3260613851616978386, 9, 3134512920467433274, 1, 1, 3463275877722727842, 3341678546183800570, 1, 3215577846753224314, 0, 3278628082408933074, 3490297015644612498, 3134512782877583338, 3359692557932505186, 3116498654729143874, 17, 3008412147871491906, 17, 3458772144762726018, 3625405098921363266, 3314656836624680858, 3490297024402024466, 3278628284230510082, 3422743278923761338, 3170541777364485890, 3323663992791533442, 3490297136071370466, 3634412135051224978, 3368699860379625434, 3517318484752492618, 3332671312305538658, 17, 3242599216791979850, 17, 3616398002905130666, 3724484213472741202, 3499304318242441114, 3616397753838815242, 3449764945533208122, 3535333175160596186, 3359692850023859994, 3458771904294791058, 3544340610378982666, 3296642515093751490, 4202148386924429318, 0, 1, 4382010372327138166, 3868600006845695098, 3949664503710066122, 1, 1, 3679448659312616802, 4012715246452646994, 4048743768526554514, 3778527902645896490, 4300945364629767226, 3922643004964865290, 3967678782119716378, 3733491730395923898, 1, 4021722046375937522, 1, 2127849667714834554, 0, 3625405391062935106, 3742498766517151490, 3481290074326574930, 3607390691989432274, 3431750714477135306, 3535333321130772106, 3323664199025379018, 3440757634625914706, 3760513427103426058, 3841578027030300362, 3625405313912604442, 3715477143159007130, 13, 3634412555874125394, 13, 3535333269733517090, 3724484454066316930, 3796541876213286690, 3616397960064255842, 3697462615825729490, 3553347762715682330, 3616398011394475706, 3472282866452694770, 3544340340156049258, 3814556489546548834, 3859592339715876602, 3706469995527726906, 3769520269984745386, 1, 3688455648382011034, 3562354884753065682, 3616397968545261378, 3751506356396278930, 3481290211451356794, 4201865834095486010, 3814556515781960802, 3814556206154376818, 3607390769232168482, 4309952457046828038, 4057751054447682650, 3931649968222570066, 3715477246171481610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_4_9_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.l T4_9.r T5_10.r suffix1586 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.l T4_9.r T5_10.r ([0, 0, 4183851400345978298, 17, 17, 17, 5, 17, 17, 4282930746741671258, 17, 3931649804494227170, 17, 17, 17, 17, 4192858505371256306, 3904628026492331834, 17, 17, 17, 4237894639092188594, 3958671333689837314, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 3742498517342029778, 17, 3616397667838871666, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3796541669996226514, 17, 3706469626043279458, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3967678807554147978, 3904628258068285322, 3688455570837710786, 3679448259821619274, 3679448551787472442, 17, 3481290073894979426, 17, 4066757621743142450, 3985692699484047170, 3796541661431539562, 17, 3769520278290187754, 17, 17, 4102786633501902338, 21, 3850585028758505290, 3796541730050263010, 3832570793323939266, 17, 3652426739610126074, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_4_9_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.r T4_9.l T5_10.l suffix1674 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.r T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_4_9_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.r T4_9.l T5_10.r suffix1674 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.r T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_4_9_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.r T4_9.r T5_10.l suffix1674 = some suffix1675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.r T3_4.r T4_9.r T5_10.l ([3553347788385305738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1675
  | decide +kernel

theorem ok_root_4_9_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.r T4_9.r T5_10.r suffix1675 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.r T3_4.r T4_9.r T5_10.r ([3404728845777897274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_4_9_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.l T4_9.l T5_10.l suffix1676 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.l T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_4_9_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.l T4_9.l T5_10.r suffix1676 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.l T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_4_9_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.l T4_9.r T5_10.l suffix1676 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.l T4_9.r T5_10.l ([4580167533891412070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_4_9_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.l T4_9.r T5_10.r suffix1677 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.l T4_9.r T5_10.r ([4192857793358693722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.r T4_9.l T5_10.l suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.r T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.r T4_9.l T5_10.r suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.r T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.r T4_9.r T5_10.l suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.l T3_4.r T4_9.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.r T4_9.r T5_10.r suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.l T3_4.r T4_9.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.l T4_9.l T5_10.l suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.l T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_4_9_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.l T4_9.l T5_10.r suffix1678 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.l T4_9.l T5_10.r ([4607760936586191262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_4_9_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.l T4_9.r T5_10.l suffix1679 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.l T4_9.r T5_10.l ([4607374381765108014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_4_9_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.l T4_9.r T5_10.r suffix1680 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.l T4_9.r T5_10.r ([4608353526557753818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_4_9_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.r T4_9.l T5_10.l suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.r T4_9.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_4_9_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.r T4_9.l T5_10.r suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.r T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_4_9_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.r T4_9.r T5_10.l suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.l.v) T1_1.r T2_1.r T3_4.r T4_9.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_4_9_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.r T4_9.r T5_10.r suffix1681 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_4.r.v).add T4_9.r.v).add T5_10.r.v) T1_1.r T2_1.r T3_4.r T4_9.r T5_10.r ([3850585020286469402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_4_9_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_1.v).add T3_4.v).add T4_9.v).add T5_10.v) T1_1 T2_1 T3_4 T4_9 T5_10 suffix1355 = some suffix1682 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_1 T3_4 T4_9 T5_10 suffix1356 = some suffix1682
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1676)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1433)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1433)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1360)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1359)
            · exact ok_root_4_9_10_b0
            · exact ok_root_4_9_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
            · exact ok_root_4_9_10_b2
            · exact ok_root_4_9_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1433)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1433)
            · exact ok_root_4_9_10_b4
            · exact ok_root_4_9_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1433)
            · exact ok_root_4_9_10_b6
            · exact ok_root_4_9_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1674)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1434)
            · exact ok_root_4_9_10_b8
            · exact ok_root_4_9_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1586)
            · exact ok_root_4_9_10_b10
            · exact ok_root_4_9_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1674)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1674)
            · exact ok_root_4_9_10_b12
            · exact ok_root_4_9_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1675)
            · exact ok_root_4_9_10_b14
            · exact ok_root_4_9_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1676)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1676)
            · exact ok_root_4_9_10_b16
            · exact ok_root_4_9_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1677)
            · exact ok_root_4_9_10_b18
            · exact ok_root_4_9_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
            · exact ok_root_4_9_10_b20
            · exact ok_root_4_9_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
            · exact ok_root_4_9_10_b22
            · exact ok_root_4_9_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1681)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
            · exact ok_root_4_9_10_b24
            · exact ok_root_4_9_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1680)
            · exact ok_root_4_9_10_b26
            · exact ok_root_4_9_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1681)
            · exact ok_root_4_9_10_b28
            · exact ok_root_4_9_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1681)
            · exact ok_root_4_9_10_b30
            · exact ok_root_4_9_10_b31

theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix1682 = some suffix1689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_11 ([0, 17, 4237894251950122770, 3544340142025959554, 17, 3958670913051567922, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1689
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix1352 = some suffix1689 := by
  have h12 : allH [] run_root_4_9 suffix1689 = some suffix1689 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

theorem ok_root_4_10 : run_root_4 T4_10 suffix1689 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([17, 0, 1794037242881881022, 0, 0, 2215778596853139530, 2963375807966865610, 9, 0, 17, 17, 17, 17, 0, 2891318751160067986, 3269620780108204122, 3080469630273317186, 3125505686421243858, 3386714856040011546, 3508311723517028362, 3368700160993245426, 3332671372334147474, 3197563392220186730, 9, 3634412221118072738, 3472282737503168306, 3796542151522694786, 3769520347336025978, 3670441164182353986, 3598383604353648418, 0, 3395721423452866746, 17, 17, 17, 17, 17, 17, 3544340374339471490, 3553347479004358866, 3440757608822122786, 17, 3368700057558181914, 17, 17, 17, 3652426507799136290, 17, 17, 17, 3733491438513825794, 3697462564101654626, 3661433870304266386, 17, 3562354729924659122, 17, 17, 17, 3242599422492887434, 3233592137456781170, 3233592094288963722, 17, 9, 3805548534541477690, 0, 4030729039937308378, 3931649701959780138, 3652426679489021690, 0, 3323664000945269010, 17, 17, 3733491240895227914, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix1763 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1344 = some suffix1763 := by
  have h12 : allH [] run_root_4 suffix1763 = some suffix1763 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix1763 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 283733513637338710, 0, 0, 0, 0, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix1771 = some suffix1784 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1702367499144424742, 0, 250810905216950118, 0, 21, 0, 0, 6979131453834554, 6230394050218562, 6776460994184650, 5302500801641226, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1784
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1784 = some suffix1794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2341878208110218990, 0, 0, 930123011897413630, 2092584398758092110, 0, 0, 151701817235546574, 583801090590588958, 1070109990315843590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1794
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1794 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1798 = some suffix1832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 4609832142061875438, 0, 3726492412609238722, 4384535969916752646, 3245319889870657778, 4610261875509261198, 4132967460238317234, 0, 9, 3591840613488797482, 3002151507731683850, 3425796765365328042, 3065429630212970874, 3282125780120819962, 2893580361131703162, 0, 3898630745431082242, 0, 3398713594447595306, 13, 4042464458915681714, 3182127395723110578, 4096490061257351894, 13, 535475630104376562, 4294438437025853446, 4005468090169185826, 0, 0, 4447473982597132358, 4608467590241129746, 3181971815974188490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1832
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1832 = some suffix1856 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 3520592920803547394, 0, 3318137156400060858, 3056919942537419250, 2903990768748206682, 0, 0, 3673670666278582082, 0, 3263851896188790866, 13, 3218952239407036586, 13, 3002607933353896178, 3389530472976762330, 4573766067561607238, 2811688734027631146, 0, 0, 3888939564793541566, 4464536750496150922, 0, 7655118165408918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1856
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1856 = some suffix1860 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([5, 3192475999161858842, 0, 1422597437363203870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1860
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_1.v) T1_1 T2_1 L3 L4 L5 suffix0 = some suffix1860 := by
  have h12 : allH [] run_root suffix1860 = some suffix1860 := rfl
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


end MUB6Joint.Seed0Native.Slab01_01
