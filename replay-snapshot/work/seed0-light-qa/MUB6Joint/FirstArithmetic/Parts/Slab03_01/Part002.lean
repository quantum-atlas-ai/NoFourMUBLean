import MUB6Joint.FirstArithmetic.Parts.Slab03_01.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix2388 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([0, 4186425172749717758, 3109150266982264838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_9 : run_root_7_0 T5_9 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix2391 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_7_0 : run_root_7 T4_0 suffix2076 = some suffix2391 := by
  have h12 : allH [] run_root_7_0 suffix2391 = some suffix2391 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

theorem ok_root_7_1 : run_root_7 T4_1 suffix2391 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 2722004105875097882, 1990649162636529662, 0, 0, 13, 3772680313621190946, 5, 2983371505993538378, 0, 5, 5, 3408099738958960602, 5, 5, 5, 5, 2812939081762216066, 2903169704237471746, 5, 5, 3953034770489037962, 4061310535143003134, 5, 3245152434154804554, 3416509264054023330, 9, 3272042429826315166, 0, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 3583371337663525870, 5, 5, 5, 5, 3227288621493490118, 3146435458419077230, 2496642447271007650, 0, 2505055279004137746, 1802457951467731546, 0, 2253288556720404866, 5, 5, 1956270866459752802, 2127645318609680634, 9, 5, 9, 1676129348245568058, 9, 1149199344211102282, 1252949441796332034, 9, 1362016047468796514, 9, 9, 2695089654659323290, 9, 9, 9, 1991706373877122738, 9, 1839863483055741146, 1747720972691937682, 977508447460862610, 1180663252419561650, 9, 2469610941135971442, 9, 0, 5, 0, 5, 2317078132177246306, 5, 5, 5, 5, 1370227969104370082, 5, 5, 5, 5, 5, 2839407316083143930, 2974726600115033162, 5, 5, 9, 5, 2108962837938296354, 2226241309411865994, 9, 5, 2335225236619793642, 5, 1919271308047710282, 1370267637422880514, 1541826816116323722, 1281022129726715786, 5, 2505974393416381150, 2524270567550038446, 9, 5, 1874784779825955898, 1956183970682135318, 9, 1785583505997820986, 1813221010552394930, 0, 0, 2894207970986431586, 2092259826087383574, 2101108321998225414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix2518 = some suffix2519 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2519
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix2519 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix2520 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix2520 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix2520 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix2520 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([3922641746054902746, 4607463057649492278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2076 = some suffix2522 := by
  have h12 : allH [] run_root_7 suffix2522 = some suffix2522 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add v.v) T1_3 T2_1 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_0.v).add v.v) T1_3 T2_1 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix2522 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix2522 = some suffix2523 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([2135018491717558134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2523
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix2523 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([0, 3062452554504371966, 3643417300746190198, 2550383197836918190, 0, 13, 3662781101085580058, 13, 13, 3181520463180118778, 13, 2549042524022660182, 2936352357920635650, 2477925382321478774, 5, 2378996667635464818, 1866346227947953098, 13, 5, 13, 5, 2001770876142820082, 0, 5, 13, 5, 1389589215351667586, 5, 13, 2612094279814847410, 0, 17, 1297042898129337218, 5, 356414685983013786, 914237883184671418, 1568304730239661802, 5, 636979146177640610, 13, 1659629950669419842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_8_0_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_0.l T5_3.l suffix2565 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_0.l T5_3.l ([3964216658590954274] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_8_0_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_0.l T5_3.r suffix2566 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_0.l T5_3.r ([4131782813914440842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_8_0_3_b2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.l suffix2568 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.l ([0, 4609109275245483506, 21, 4465723656666531490, 4610076605239764530, 4609346571299886914, 4438482971073705722, 13, 4610384252887762818, 4382825998605874530, 4608327268874138842, 4608809873893004754, 4609214974830495090, 3833866376640984818, 4149364803825038962, 4383981563469977450, 4609575355835537098, 21, 13, 4608269515795362278, 21, 4609003345853764190, 4609302782089822758, 4212291483480355718, 4518773881116291734, 13, 4609566449436324566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_8_0_3_b2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.r suffix2595 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.r ([0, 21, 21, 21, 4276547289376536250, 21, 4610564993499932426, 4610732479918548602, 4608732180984091794, 4609066690065667114, 4609549621233575194, 4609831426750506154, 4095682548640380458, 4014908266935260642, 4609918892820837962, 4466050454885549530, 21, 21, 21, 21, 4609145193956676126, 21, 4609839514606736006, 4610086140033999390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_8_0_3_b2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.l suffix2619 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.l ([0, 13, 4295365325376685834, 13, 4079350872350410802, 13, 3997322908063082282, 4448052306396423802, 13, 3854118115865585578, 3682326020190849130, 4106069004972763106, 13, 3584086855573227698, 13, 4474915575191200542, 13, 13, 4213917902424196170, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_8_0_3_b2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.r suffix2639 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.r ([0, 4610934044280465018, 21, 4196893064327731042, 4557594450738017978, 4458057860929898426, 4611409229903415066, 3989850626209302626, 4251393741804214242, 4610481303414457818, 4610679644785837402, 4241849896107947794, 4611584981679191618, 4610986777071642410, 4611172027382662778, 3944832222297704506, 4179336302510823314, 4430719604702094538, 21, 4610261316012008062, 21, 4304539651614655478, 4611118755069448934, 4610599733002814246, 4610784863063188150, 4070519596197127402, 4440228181870650318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_8_0_3_b2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.l suffix2666 = some suffix2694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.l ([0, 3825940602243676370, 3718021736385812602, 13, 4006937430403856666, 5, 9, 13, 3416860764188690970, 5, 3474220881356257306, 3762845703093614962, 3700077401678002370, 5, 5, 5, 3083172578730514930, 4609874379897943338, 13, 13, 5, 5, 13, 4591868425864655906, 5, 5, 5, 4006594228233696946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2694
  | decide +kernel

theorem ok_root_8_0_3_b2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.r suffix2694 = some suffix2719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.r ([0, 9, 9, 3898913084444256410, 3835924593024501794, 9, 9, 3442942215087101906, 9, 3628204967974770754, 3592326013774563274, 9, 3092294436431903082, 9, 4610687812636800314, 4610846511527191738, 4106267319447213898, 4285141149737284598, 4312435683915215750, 4610164762921776054, 4610420253144716094, 5, 9, 3907673907195893346, 3817725467972351506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2719
  | decide +kernel

theorem ok_root_8_0_3_b2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.l suffix2719 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.l ([0, 13, 13, 13, 3737042115514550706, 13, 3309534403450661378, 13, 3201131686556281658, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_8_0_3_b2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.r suffix2731 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.r ([0, 4206032202911385938, 4215118987775715514, 3782799391985265058, 17, 3566204903148137066, 3530150112986941906, 17, 3989595829930838314, 3899533217591715938, 3629773761661151690, 3728976502257477914, 3210130648063453778, 3210148613911439786, 3274112595792980858, 3337163471461345954, 13, 4593385752018216274, 13, 4331614024059495634, 4611198037990564822, 3827465953212220986, 4170179329274832202, 4016555563389294298, 4215030872227571234, 13, 3882089689869469458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_8_0_3_b2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.l suffix2758 = some suffix2791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.l ([0, 3449798994635519466, 3751689874629981514, 3877604916457305530, 531, 5, 3306431645355079314, 543, 543, 17, 2801246219961800306, 2522022648657385250, 543, 5, 2594256601401521906, 2233792306345899962, 543, 3868879613203575438, 4166266850780377478, 4499452938476843182, 4608023440660254790, 5, 3725415506996359982, 3842578517678093054, 4221131703499878830, 17, 17, 17, 3449763828768395830, 5, 5, 2900544421617464310, 3152922068354331390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2791
  | decide +kernel

theorem ok_root_8_0_3_b2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.r suffix2791 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.r ([0, 4103137994205033586, 4535659754642469702, 531, 547, 3554340919593399818, 3716782956149044602, 543, 547, 3017419207906932186, 3287635438583215370, 555, 547, 2774567883689162362, 2972902386344916458, 543, 547, 4508707711143112766, 4518137328811307014, 4608494379168198702, 4581868914567225350, 3977815152505385542, 4257267207878209814, 4608775715842601038, 4609207084900708366, 3544339969851978270, 3850637735593242814, 3868598791514640494, 3977169173543858182, 3234092929412756278, 3432427406407758414, 3432347744050606542, 3752323460093702214] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_8_0_3_b2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.l suffix2824 = some suffix2857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.l ([0, 543, 531, 759, 535, 543, 543, 543, 543, 543, 535, 535, 535, 543, 543, 543, 535, 4239400185491210798, 4609038556963922158, 13, 3988500428141151126, 3852451256617644918, 4348216651258409438, 13, 3673503540294124690, 3323750065091474054, 3796724868887883918, 2955857524590544074, 3244334260066091958, 3008682632557884102, 543, 2739851412978164906, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix2857
  | decide +kernel

theorem ok_root_8_0_3_b2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.r suffix2857 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 4609426057087713470, 4609743111262822518, 4421241816554340902, 4610705579823722822, 759, 547, 4070255713968628558, 4593253812731683190, 759, 763, 535, 539, 759, 547, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_8_0_3_b2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.l suffix2890 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.l ([0, 5, 5, 2739544684484360426, 3019049524724234370, 5, 5, 5, 2551071099064261098, 5, 5, 5, 2117508084438923370, 5, 5, 5, 5, 5, 5, 3609090921729094698, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_8_0_3_b2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r suffix2918 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r ([0, 3099947922125395850, 3127295087000237882, 3163552015502186498, 3190881708450011010, 5, 9, 2668437608777324882, 2740688888660146394, 2486830002453084042, 2640154862746072866, 2315912972884506618, 2532363071926531938, 5, 9, 2001122716106619218, 2190617025309219026, 3554855044811584546, 3762249497527186262, 3924650930225541926, 4294315741206802886, 5, 5, 3380014570755061162, 3492895081331741986, 5, 3081595175621882854, 2964531916893582302, 3198974389987046110, 5, 5, 5, 2776023018214782218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_8_0_3_b2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l suffix2951 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l ([0, 543, 543, 543, 543, 2128303067429338278, 2425857860194319250, 1985062696557112526, 2237844817120365822, 543, 543, 132548333359472318, 543, 1095827947241077642, 543, 7063887307997006, 543, 3442949145197360442, 3880211724971365358, 13, 3335962265993397762, 13, 3398660815400728170, 13, 2468989732768445714, 543, 2271802137328760266, 543, 5, 543, 1695746004377892866, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_8_0_3_b2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r suffix2983 = some suffix3016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r ([0, 543, 547, 551, 547, 1809889365887662370, 547, 551, 551, 543, 547, 543, 547, 543, 547, 543, 551, 767, 547, 551, 767, 3809020698991523154, 3800198887553610970, 3291625557965981426, 3593868273036699130, 543, 547, 543, 551, 543, 767, 543, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix3016
  | decide +kernel

theorem ok_root_8_0_3_b2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.l suffix3016 = some suffix3017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.l ([4401969574811865950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3017
  | decide +kernel

theorem ok_root_8_0_3_b2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.r suffix3017 = some suffix3018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.l T5_3.l.r ([4609646206995820590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3018
  | decide +kernel

theorem ok_root_8_0_3_b2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.l suffix3018 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_8_0_3_b2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.r suffix3019 = some suffix3020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.l T4_0.r.r T5_3.l.r ([4475416952233812174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3020
  | decide +kernel

theorem ok_root_8_0_3_b2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.l suffix3020 = some suffix3021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.l ([3763003819223414050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3021
  | decide +kernel

theorem ok_root_8_0_3_b2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.r suffix3021 = some suffix3022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.l T5_3.l.r ([4222908074916049358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3022
  | decide +kernel

theorem ok_root_8_0_3_b2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.l suffix3022 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_8_0_3_b2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.r suffix3023 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.l T3_8.l.r T4_0.r.r T5_3.l.r ([3773132486338581310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_8_0_3_b2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.l suffix3024 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.l ([3734281248248427110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_8_0_3_b2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.r suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.l T5_3.l.r ([3789015701356212230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_8_0_3_b2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.l suffix3026 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.l ([3546021764611314254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_8_0_3_b2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.r suffix3027 = some suffix3048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.l T4_0.r.r T5_3.l.r ([0, 4204137447017578502, 21, 4357936464099237894, 4286020011007967238, 4177361976242724870, 4123512646712967174, 4223101024843374710, 4250294498398920710, 3743944092475432966, 3735218591292194822, 3798637628276899870, 3798884214948831238, 3609073529052524550, 3609364048974258182, 3654812573463101446, 3655050419834626054, 1, 1, 3582728762777100294, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3048
  | decide +kernel

theorem ok_root_8_0_3_b2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.l suffix3048 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.l ([3055174431874741314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_8_0_3_b2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r suffix3049 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r ([3379909096219078918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_8_0_3_b2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l suffix3050 = some suffix3051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l ([2812735468762666010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3051
  | decide +kernel

theorem ok_root_8_0_3_b2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r suffix3051 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r ([0, 4240719915909337094, 4177872269100367878, 3935050967982391766, 4313784345121996814, 4169022643036221710, 4358512794442215430, 13, 3971704286700175886, 3492190898487857158, 3519529455954669574, 3520029773385269254, 3538282104119427078, 3244756689416614166, 3452265560086016006, 3344846320299413582, 3444194342266359814, 13, 1, 1, 13, 1, 13, 3474352430696779782, 1, 3510864527915458566, 3493008750919860230, 5, 1, 13, 3461729637643444230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_8_0_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_0.r T5_3.l suffix2567 = some suffix3082 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_1.l T3_8.l T4_0.r T5_3.l suffix2568 = some suffix3082
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2758)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2619)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2595)
            · exact ok_root_8_0_3_b2_b0
            · exact ok_root_8_0_3_b2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
            · exact ok_root_8_0_3_b2_b2
            · exact ok_root_8_0_3_b2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2719)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2694)
            · exact ok_root_8_0_3_b2_b4
            · exact ok_root_8_0_3_b2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2731)
            · exact ok_root_8_0_3_b2_b6
            · exact ok_root_8_0_3_b2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2890)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2824)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2791)
            · exact ok_root_8_0_3_b2_b8
            · exact ok_root_8_0_3_b2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2857)
            · exact ok_root_8_0_3_b2_b10
            · exact ok_root_8_0_3_b2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2918)
            · exact ok_root_8_0_3_b2_b12
            · exact ok_root_8_0_3_b2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2983)
            · exact ok_root_8_0_3_b2_b14
            · exact ok_root_8_0_3_b2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3024)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3020)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3018)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3017)
            · exact ok_root_8_0_3_b2_b16
            · exact ok_root_8_0_3_b2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3019)
            · exact ok_root_8_0_3_b2_b18
            · exact ok_root_8_0_3_b2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3022)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3021)
            · exact ok_root_8_0_3_b2_b20
            · exact ok_root_8_0_3_b2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3023)
            · exact ok_root_8_0_3_b2_b22
            · exact ok_root_8_0_3_b2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3048)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3026)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3025)
            · exact ok_root_8_0_3_b2_b24
            · exact ok_root_8_0_3_b2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3027)
            · exact ok_root_8_0_3_b2_b26
            · exact ok_root_8_0_3_b2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3050)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3049)
            · exact ok_root_8_0_3_b2_b28
            · exact ok_root_8_0_3_b2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3051)
            · exact ok_root_8_0_3_b2_b30
            · exact ok_root_8_0_3_b2_b31

theorem ok_root_8_0_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_0.r T5_3.r suffix3082 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_0.r T5_3.r ([0, 4609964131786007690, 4610457400315322838, 4611014673084523714, 4611455465682334118, 3646448760687183410, 3682812298866943066, 3881791974707242482, 3891107922039227222, 0, 4608183739036086934, 547, 4609489693223100982, 3708145313059968274, 4024074259720570050, 4060437531612349422, 3616398571751756750, 4111794745703363158, 4553552635918159910, 3171245715158463770, 3360669707056010330, 3442284359241298838, 21, 4483133036529582086, 21, 1, 4492474460711030790, 1, 1, 3950657903566860294, 1, 1, 3797847828298584070, 1, 4249440115100876806, 0, 539, 4610535853541708526, 539, 4043701936254358762, 547, 4611252742291669862, 539, 3891107244863296922, 539, 771, 539, 539, 547, 547, 539, 771, 4610024925348724750, 1, 4610908327806382286, 4611093410722770990, 4610473405003808782, 4430483746614853638, 4611471036508045526, 4611656201003634702, 763, 3915750359802183686, 539, 763, 547, 763, 763, 763, 0, 4610813239801475534, 5, 4611543374289256950, 3819050003104838842, 4393599593972658182, 3399094544451507290, 4034178320606781470, 3373150707560485782, 3282999705021190862, 21, 1, 1, 1, 1, 3880794463400448006, 1, 1, 3674046685661691910, 1, 0, 9, 3227148171778983682, 9, 9, 9, 9, 2667910925527856858, 2767315650080945722, 9, 9, 1, 4501877439982260382, 1, 9, 3484099237417293010, 9, 1, 3442459281071272318, 1, 9, 2956448684050478114, 3064843110010647398, 3443919809772601918, 0, 547, 3444424657407714954, 547, 3373193372781135698, 2804539521749305586, 9, 2841636442774309370, 2931761521117317386, 547, 547, 547, 547, 547, 2290795685788551226, 547, 1747395685002294634, 4611040575690195126, 4557226512329719814, 4143307840625967830, 4053236354808996454, 3746270535155274866, 3746420412333745094, 3593868848419448154, 3575854892266218682, 547, 547, 547, 547, 547, 3137823950218162806, 547, 547, 0, 3530257165046400362, 3364186474308163162, 9, 17, 2831544772867769658, 2724676220339963354, 2769712388714165410, 9, 2247013038280247306, 1, 3954157553890623958, 1, 3539826438928335870, 1, 3512524011401158662, 1, 3219183653144932710, 3075956321445618222, 1, 21, 3971089939308691462, 4088144091449561094, 3935746742601678854, 1, 1, 1, 0, 21, 4205069927500341254, 21, 1, 1, 4160319683567460358, 1, 1, 1, 3772056414455480326, 1, 1, 1, 3628213844714684422, 1, 21, 1, 1, 1, 1, 1, 3326332737772982278, 1, 0, 1, 1, 4205768837970255878, 1, 4241551669368934406, 1, 4287422573545177190, 4170329524290125862, 3510777600894009350, 1, 3529451191520280582, 1, 3461554560524890118, 1, 3453360369109368838, 3435443118297096198, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_8_0_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_0.l T5_3.l suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_0.l T5_3.l ([3154693989051873186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_8_0_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_0.l T5_3.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_0.l T5_3.r ([3227271377210979794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_8_0_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_0.r T5_3.l suffix3325 = some suffix3405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_0.r T5_3.l ([0, 3065227857476073978, 3101424669320050810, 2696459913235118738, 3003210977852488002, 2217962618897824010, 2524656491848128410, 1534258960326982170, 0, 2263843331487357730, 2390014721725917810, 2102658590462020814, 2300747039113620394, 2056642684515285906, 9, 1877179872643353830, 17, 1452633101442816890, 1750064328334359194, 872701654786547134, 1372627936710806558, 5, 9, 944596684312296854, 1327429272845806686, 2948662324803311706, 2993769149382293450, 2877514293705656634, 3066947313389570186, 5, 2588295889855617362, 2427066670149442338, 2562069681379600946, 5, 2290610143202596658, 1652166222986344706, 2012815347873896434, 5, 5, 1309769952168672074, 1724075249298192914, 1255264739332717098, 1435967752220178682, 3263403439043901138, 3547561730320102586, 13, 3282372067692426594, 5, 2839925620870214598, 2290740226844259842, 0, 3718851864167445470, 4016529424076763806, 13, 3620590640719365202, 5, 5, 13, 3264964599013938882, 5, 2984119965226889958, 2813716232396509982, 3174663969122021646, 5, 5, 5, 2517024494388770146, 13, 4124255159443951622, 13, 5, 5, 13, 3426069906669809670, 5, 5, 5, 5, 5, 2084221757207606690] ++ tail) = some tail from by
      intro tail
      rfl) suffix3405
  | decide +kernel

theorem ok_root_8_0_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_0.r T5_3.r suffix3405 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_0.r T5_3.r ([0, 9, 3057272714754230154, 17, 2714116020489213522, 9, 0, 9, 9, 17, 17, 9, 9, 1678925711268186898, 1877154626825243186, 1588660204674419594, 3029873031019255626, 9, 3139005414141110202, 17, 9, 17, 2443935089780373162, 2552197583086048794, 2301011102293694218, 2463193826214086202, 9, 9, 1967278760276343098, 2129461363937757314, 2427227314810782678, 1877330050470500226, 3655996292598543054, 3629897430263673366, 3101671458644947206, 1, 0, 4106856923968303574, 1, 3792026768302162782, 3746991261595771622, 3246221296907236842, 17, 17, 3200653592910360990, 3408228434252369926, 3373183498947596294, 3373184104445218822, 5, 2813608242116785226, 2733619797693461570, 2832699492006343630, 1, 4125020222286331910, 1, 1, 1, 3417173079257870342, 1, 5, 1, 3417814694927077382, 1, 2679067791586230278, 2696496887896208382, 2264938016042644294, 2418430500428017958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_8_0_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_0.l T5_3.l suffix3472 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_0.l T5_3.l ([2963375591463008458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_8_0_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_0.l T5_3.r suffix3473 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_0.l T5_3.r ([4030932339407188262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_8_0_3_b10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.l T5_3.l.l suffix3475 = some suffix3476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.l T5_3.l.l ([2247303208826898170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3476
  | decide +kernel

theorem ok_root_8_0_3_b10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.l T5_3.l.r suffix3476 = some suffix3501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.l T5_3.l.r ([0, 17, 17, 2179749884154058530, 2323865316816557714, 2161735635172185882, 2287836656322983578, 1873505293673682786, 2008613617099708098, 17, 17, 1450167049345529866, 1504210459387525042, 17, 17, 2693159881442489326, 2900325678932480726, 5, 2756360143774937982, 2504008808376750998, 2702237801000202846, 17, 17, 17, 2008613291738969266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3501
  | decide +kernel

theorem ok_root_8_0_3_b10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.r T5_3.l.l suffix3501 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.r T5_3.l.l ([0, 1630310258111850626, 535, 1103511904479087058, 535, 1179950380993599746, 543, 139618498999356186, 535, 17, 17, 779130255476009466, 788137639397452226, 923245597361903922, 941260163224140026, 184655233403472498, 103590693438327362, 17, 2422943500916077658, 2090239477768783322, 2270533108113949946, 1936554603545466170, 2107691569681978386, 1666901009717249474, 759, 17, 9, 1495202330334365282, 17, 1531231349748667922, 995302685688321794, 1013317264619976234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_8_0_3_b10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.r T5_3.l.r suffix3533 = some suffix3566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_0.r.r T5_3.l.r ([0, 535, 555, 535, 535, 555, 547, 535, 555, 1387116552220649594, 1441159979551442970, 788137897070168442, 779131067157235994, 950267602812532906, 959275111070062658, 4529445892024834, 555, 763, 555, 535, 555, 759, 555, 759, 555, 17, 2017620354388681946, 1576267329852458378, 1675364375917380722, 1603289132672931146, 1675346980013315138, 1031331929459356938, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix3566
  | decide +kernel

theorem ok_root_8_0_3_b10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_0.r.l T5_3.l.l suffix3566 = some suffix3567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_0.r.l T5_3.l.l ([1630864067071572050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3567
  | decide +kernel

theorem ok_root_8_0_3_b10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_0.r.l T5_3.l.r suffix3567 = some suffix3590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_0.r.l T5_3.l.r ([0, 5, 2063175515212085090, 1567638741852354602, 1711965241920714674, 5, 5, 1496320044580206794, 1067361278168561786, 1112459087276144674, 5, 977887462170818770, 5, 5, 2216288527782507690, 2369613396757705710, 5, 5, 5, 5, 1747598104288294122, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3590
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_01
