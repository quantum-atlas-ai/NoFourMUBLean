import MUB6Joint.FirstArithmetic.Parts.Slab08_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_0.v).add v.v) T1_8 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8792890816277458, 612485826947026318, 1175320761739373966, 0, 8221437137898474, 423334951633219574, 1115520524217732222, 206378339633016158, 0, 413589160567566334, 990780124608974846] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([207161800589217158, 0, 224383941772570294, 0, 8053027804565062, 0, 8035487158136342, 0, 0, 98360988407750654, 2742074410747403702, 3209705734061784550, 3002627699816918206] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix24 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2168958351809969298, 7922550481234898, 0, 21, 21, 2976024199938399470, 0, 0, 0, 9, 0, 9, 9, 9, 2470719064183319146, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix41 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3309096362535433282, 9, 3371992653891720818, 3281639822022858010, 3426146109821121214, 5, 9, 2795022123329943810, 9, 0, 5, 5, 5, 9, 2741031833208715346, 9, 0, 9, 5, 9, 9, 9, 5, 9, 5, 5, 9, 9, 5, 9, 5, 9, 5, 5, 0, 3665565655827813158, 3444731442897088750, 0, 5, 5, 5, 5, 5, 2192325757596857666, 1993812089063339834, 0, 5, 3426128156857439634, 3390450658098918626, 5, 5, 3345186697845634242, 3192521217726419846, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2849390860199843394, 2390370851825300802, 5, 5, 0, 5, 1507665042315670930, 5, 5, 1088749614916242194, 3996919135836567218, 2280726356192917262, 53805696846136890, 7541839756339562, 0, 0, 0, 9, 9, 0, 9, 9, 9, 3146619347455043618, 3056494818867869426, 9, 3164783425575130538, 9, 3290796151131572178, 9, 3353978641929385162, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 5, 5, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3173807993677575818, 3327295058091595010, 3494674567987532962, 3462596655448601374, 2317579187746404522, 2398837297517033610, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3056784548771637306, 2669281724469491882, 0, 9, 3074658192612837618, 5, 9, 3200838189966133218, 3317843862297233306, 3345032225051776930, 9, 9, 9, 3191949823866472290, 3317931926306645762, 3318129477622568674, 9, 2750214524827122026, 5, 5, 9, 2885348979236755570, 3065334660426954834, 5, 9, 2633217786027989314, 9, 2714291143485585722, 9, 2795391447567734810, 3002381142926079962, 2885454420684044242, 0, 3173987763828668434, 3102114965053568914, 3246414325622413050, 2750381461616195762, 5, 2561397514703206490, 2624513476457494530, 2173798079406790730, 1396114446725354938, 0, 9, 9, 3309026002380678762, 3246239163970860562, 9, 9, 9, 2507240047274801394, 9, 9, 9, 2714467340224042802, 9, 9, 2453447909764757146, 0, 3048546367706707450, 2201447987936999226, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_0.v).add T3_4.v).add v.v) T1_8 T2_0 T3_4 v L5

noncomputable def run_root_4_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_4.v).add T4_0.v).add v.v) T1_8 T2_0 T3_4 T4_0 v

theorem ok_root_4_0_0 : run_root_4_0 T5_0 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_1 : run_root_4_0 T5_1 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_2 : run_root_4_0 T5_2 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_3 : run_root_4_0 T5_3 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_4 : run_root_4_0 T5_4 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_5 : run_root_4_0 T5_5 suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_4_0_6 : run_root_4_0 T5_6 suffix296 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_6 ([0, 1, 2903118109462229358, 2848951768891519254, 2803669551026270398] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_4_0_7 : run_root_4_0 T5_7 suffix301 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_7 ([0, 3210140196913246214, 3647603442567368998, 3511722553610493958, 1, 3003123641492025350, 1, 0, 1, 3980430893784232286, 1, 5, 3475074437386916774, 3290611132800168814, 1, 0, 3701356529434227326, 3610726896380719110, 3502978081541017870, 5, 5, 5, 5, 2264017936366695842, 3092144930294804486, 2578883295194378710, 0, 0, 1, 3493334231179988998, 1, 3483139276235862158, 1, 4054400975606116494, 3001132453053972486, 0, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 3353635834820383342, 3002521846500291078, 5, 5, 1, 1, 1, 3191682462153298230, 2642374991949066406, 5, 5, 1, 1, 1, 1, 0, 3381777324646068366, 2688231169056379598, 5, 1, 2985047348586344454, 1, 2841222907390775302, 2687554952460398598, 1, 2480521788307542022, 1, 2417018163158151174, 2408151811383882446, 1552564103183070258, 5, 5, 2623832657422209030, 1930532775144525830, 2524251917123211270, 1938888789321576462, 1813800295835103590, 674463962745533150, 5, 980079611066970902, 2254590625564585990, 1372095922102996998, 2173085873421627398, 1443599104981258246, 2380471555151720454, 1786154056389939206, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2839160414426206214, 1, 2892525941848797278, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2343800181292724230, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2154878184555917318] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_4_0_8 : run_root_4_0 T5_8 suffix446 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_8 ([0, 3273523758381891590, 0, 1777312175182574858, 0, 3245837497207435838, 3691166722241036294, 9, 2839220505363936554, 3472807751208022678, 2478083713199335570, 2172943011539685542, 1380397334972548874, 2676503106378653918, 1902094617141388970, 1920917190654355754, 0, 2318680914155262638, 476159350012899846, 1015773148622074534, 7645544054026830, 349338195881341414, 0, 2795711344306585606, 3074315294351777798, 9, 2246211540626038790, 9, 1, 9, 9, 0, 2768051316792611278, 9, 9, 3299037367619342342, 9, 9, 9, 2264286562792497158, 9, 9, 1, 9, 1, 9, 1632273801976738542, 475094584854599834, 9, 9, 2541579792226332678, 9, 9, 9, 907802184810402310, 7178642654980122, 1514837731257856646, 9, 2064770810985881606, 9, 9, 9, 853635706539935226, 1704253189239583094, 0, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 3027881329341267974, 9, 9, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2181178048687882486, 9, 943919930601431134, 439419680304792938, 1209095411935006870, 9, 1740617715202105350, 1114599422682580178, 1830249602459697158, 9, 0, 9, 9, 1506209507031855254] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_4_0_9 : run_root_4_0 T5_9 suffix581 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_9 ([1182806238755216346] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_4_0_10 : run_root_4_0 T5_10 suffix582 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_4_0_11 : run_root_4_0 T5_11 suffix582 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_4_0 : run_root_4 T4_0 suffix296 = some suffix582 := by
  have h12 : allH [] run_root_4_0 suffix582 = some suffix582 := rfl
  have h11 := prepend (f := run_root_4_0) ok_root_4_0_11 h12
  have h10 := prepend (f := run_root_4_0) ok_root_4_0_10 h11
  have h9 := prepend (f := run_root_4_0) ok_root_4_0_9 h10
  have h8 := prepend (f := run_root_4_0) ok_root_4_0_8 h9
  have h7 := prepend (f := run_root_4_0) ok_root_4_0_7 h8
  have h6 := prepend (f := run_root_4_0) ok_root_4_0_6 h7
  have h5 := prepend (f := run_root_4_0) ok_root_4_0_5 h6
  have h4 := prepend (f := run_root_4_0) ok_root_4_0_4 h5
  have h3 := prepend (f := run_root_4_0) ok_root_4_0_3 h4
  have h2 := prepend (f := run_root_4_0) ok_root_4_0_2 h3
  have h1 := prepend (f := run_root_4_0) ok_root_4_0_1 h2
  have h0 := prepend (f := run_root_4_0) ok_root_4_0_0 h1
  exact h0

theorem ok_root_4_1 : run_root_4 T4_1 suffix582 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([4607672141326410702, 3549787135852671794] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix584 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([13, 7339452584241506] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix586 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix588 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([2489368417770748546, 693552011456146406, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix591 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 3764267951362713442, 0, 2044370344203101126, 0, 3800516504677243706, 0, 9, 2949309881315535290, 9, 9, 9, 1823155343166685182, 0, 2318177520999997022] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_4.v).add T4_11.v).add v.v) T1_8 T2_0 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_2 : run_root_4_11 T5_2 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_3 : run_root_4_11 T5_3 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix606 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_6 ([0, 9, 2822141122363372270, 2957231579128074750] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_4_11_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.l T4_11.l T5_7.l suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.l T4_11.l T5_7.l ([3466951082271773318] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_4_11_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.l T4_11.l T5_7.r suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.l T4_11.l T5_7.r ([3737588610953663546] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_4_11_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.l T4_11.r T5_7.l suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.l T4_11.r T5_7.l ([3435575307237232646] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_4_11_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.l T4_11.r T5_7.r suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.l T4_11.r T5_7.r ([3837062901579411774] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_4_11_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.r T4_11.l T5_7.l suffix615 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_4_11_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.r T4_11.l T5_7.r suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.r T4_11.l T5_7.r ([4467567806743028350] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_4_11_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.r T4_11.r T5_7.l suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.l T3_4.r T4_11.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_4_11_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.r T4_11.r T5_7.r suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.l T3_4.r T4_11.r T5_7.r ([3962654304529768454] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_4_11_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.l T4_11.l T5_7.l suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.l T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_4_11_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.l T4_11.l T5_7.r suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_4_11_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.l T4_11.r T5_7.l suffix617 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.l T4_11.r T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_4_11_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.l T4_11.r T5_7.r suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.l T4_11.r T5_7.r ([3273709200633573382] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_4_11_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.r T4_11.l T5_7.l suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_4_11_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.r T4_11.l T5_7.r suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_4_11_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.r T4_11.r T5_7.l suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.r.v).add T5_7.l.v) T1_8.l T2_0.r T3_4.r T4_11.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_4_11_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.r T4_11.r T5_7.r suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_4.r.v).add T4_11.r.v).add T5_7.r.v) T1_8.l T2_0.r T3_4.r T4_11.r T5_7.r ([3300142182431981574] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_4_11_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.r T2_0.l T3_4.l T4_11.l T5_7.l suffix620 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_8.r T2_0.l T3_4.l T4_11.l T5_7.l ([0, 9, 1, 9, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_4_11_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.r T2_0.l T3_4.l T4_11.l T5_7.r suffix634 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_8.r T2_0.l T3_4.l T4_11.l T5_7.r ([0, 3228022566990882562, 3138161311308887962, 9, 3228163407558248170, 3466845400306017586, 3408482962326382122, 3575248639689999370, 3436006126371022122, 9, 9, 2849478580611708818, 2642471069729142842, 9, 9, 3083718683822036442, 0, 9, 17, 3381214927928743762, 3129144950889011354, 9, 3255228676550027106, 3655899509804807634, 3408315548796311346, 3255369448397997882, 17, 9, 3584114860938184058, 3246546872607418130, 9, 9, 3128877129613326298, 2813743589420702026, 9, 9, 3426053347116996178, 3092887811933845474, 9, 17, 2939994483798665186, 2489827708690680226, 9, 9, 3282224332711708178, 2823050375528802290, 2732591870284646194, 2327557917193107474, 3047976008934180066, 0, 3476433468116895002, 2661167491864455170, 9, 3066500606608000466, 2391321044618209322, 2706661838658373082] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_4_11_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.r T2_0.l T3_4.l T4_11.r T5_7.l suffix690 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_8.r T2_0.l T3_4.l T4_11.r T5_7.l ([0, 1, 3399115406725699066, 1, 3628886605054727426, 1, 1, 1, 3444318649025836306, 1, 3647085884726449054, 1, 1, 9, 3074544255720715946, 3317510031669581234, 3254635215149594114, 1, 3443901229744796462, 3727425533114314958, 9, 3029657956237088242, 3272606139999941866, 3164730545938142418, 1, 1, 3443778239657095174] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_4_11_7_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l ([3390283751374370418] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_4_11_7_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r ([3336565371337799450] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_4_11_7_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l suffix720 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l ([3683219397343245682] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_4_11_7_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r suffix721 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_4_11_7_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l suffix721 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l ([3746226563280311230] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_4_11_7_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r suffix722 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r ([3728528158399763682] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_4_11_7_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l suffix723 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l ([4304944887289024726] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_4_11_7_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r suffix724 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r ([3854505141868311494] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_4_11_7_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l ([3381531759076267370] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_4_11_7_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r suffix726 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r ([3210904455141922322] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_4_11_7_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l suffix727 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l ([3647489822105924542] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_4_11_7_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r ([3237855040470897938] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_4_11_7_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l ([3872723374601056678] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_4_11_7_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r suffix730 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r ([3665926613653050134] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_4_11_7_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l suffix731 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l ([3872494376139083782] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_4_11_7_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r suffix732 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r ([3828055419150577846] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_4_11_7_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l suffix733 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l ([2948583920174962490] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_4_11_7_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r ([2723645358918367226] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_4_11_7_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l ([3146777007115441810] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_11_7_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r ([2840790940044490634] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_4_11_7_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l suffix737 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l ([0, 3907912041657201874, 3745852548938192362, 4168988569412080666, 3997939379430102370, 1, 4088073550218703862, 1, 4448194012389307110, 1, 3683017881772090762, 1, 3935113525536904410, 1, 1, 1, 1, 3772619455141827850, 3547509567639639642, 5, 5, 1, 3916699415896060994, 1, 4294728727754937126, 9, 3435144135025210890, 3970777804386579390, 3673654208822318434, 1, 3871918815557342102, 1, 4258972944626848286] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_4_11_7_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r suffix770 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r ([0, 3538778985753573154, 3282231655631681690, 3790887656154240722, 3880991190941037906, 3628929868260447978, 4232126285175723138, 3799824229193389730, 3426453101197989610, 3066393339800787106, 3665064166856103530, 3192282482195667058, 3827238528474993858, 3476177183124379282, 4196410024336667566, 3827369194274231770, 3281893624525584314, 2930739941673146722, 5, 5, 3637563864921945562, 3290909379355383730, 3880467531466536266, 5, 3084003757981374370, 2597825644896557474, 3300013284093835066, 2750780184972974498, 3502750854454392162, 3012077929245251474, 3862805199898653770, 3254981350993688330] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_11_7_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l suffix802 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l ([3529442487355568798] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_4_11_7_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r suffix803 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r ([0, 5, 3790834622242174466, 4286019810153722662, 3610470735358531058, 5, 5, 5, 5, 5, 5, 5, 3745078094067659850, 3164192417607841506, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_4_11_7_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l suffix819 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l ([0, 9, 3291239718174238658, 3057192944326965450, 9, 3228409449054660434, 3629009879205627322, 3390477089327060714, 3156334271420581818, 1, 3521178858313868666, 3219648480274990786, 9, 2633819888903047570, 3029890322557573210, 2723794767945283978, 9, 2895028882038859770, 3372128924614071874, 3039020546855712682, 9, 2840968094324336738, 2453851748359293362, 9, 2652177893385652250, 3201273940167845402, 2778146372189988762] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_4_11_7_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r suffix846 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r ([2327733349427787578] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_4_11_7_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l suffix847 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l ([0, 5, 5, 5, 3881096692517737714, 3629070537029400146, 5, 5, 3291362730332673882, 2985337411320608930, 5, 5, 3755268895367328906, 3435750348184335866, 4142419510877311758, 3701242068111193330, 5, 5, 5, 5, 3601614189790590346, 5, 5, 5, 2957929382463813658, 2534801698521962906, 5, 5, 3408254427116868922, 2949124300075357938, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_4_11_7_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r suffix879 = some suffix880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r ([2291580819250083378] ++ tail) = some tail from by
      intro tail
      rfl) suffix880
  | decide +kernel

theorem ok_root_4_11_7_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l suffix880 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l ([0, 1, 3593227656258798898, 1, 3845340896504648778, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 3273322738112775626, 3880978825729970982, 3511846031819257058, 1, 3782203485683671766, 1, 4196296839063220462, 1, 3066579805804905874, 1, 3291601113902220394, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_4_11_7_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r suffix913 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r ([0, 3264684459368818354, 3494305930843174402, 2967788630215874658, 3728573131001521186, 3247056951513261634, 4115785426536673966, 3620828503378023706, 3265106568763024802, 3503798302629839822, 3909121796605460958, 3003897876861756746, 2814175160619001746, 2111982595094735378, 3012183482361566970, 2228978603750201842, 3309553913990694106, 1963, 1963, 1963, 2436427452585756586, 2616438963709994690, 1589767348903733754, 2976877532715836522, 1995092505222948794, 1963, 1963] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_4_11_7_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l suffix940 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l ([0, 1, 4259530736324563670, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4322032126913286478, 3862831571048330118, 5, 5, 1, 4303771550005145606, 1, 4077896454725693566, 1, 3656163444135662206, 1, 3574240693326967374, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_4_11_7_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r suffix973 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_8.r.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r ([0, 3827413174823335170, 2921916971592726506, 3592429948687562026, 4592875973132677310, 3602013291808535754, 4141614394683421142, 3416569661452252418, 3638895678445851666, 2625453452204242850, 3583972505095730110, 2651507480528967466, 4232984536041132038, 3427235198275998534, 4115015353023328262, 3354069022516466518, 3173877087161284170, 2363268307617741098, 5, 5, 1963, 1963, 3537569550222488358, 2893659815744108026, 2877488523365987658, 1625592762227030394, 2831269359253452098, 1948668861855258722, 1963, 1963, 3492903256185630942, 1963] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_4_11_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_8.r T2_0.l T3_4.l T4_11.r T5_7.r suffix717 = some suffix1005 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_0.l T3_4.l T4_11.r T5_7.r suffix718 = some suffix1005
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix733)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix725)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix721)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix720)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix719)
            · exact ok_root_4_11_7_b19_b0
            · exact ok_root_4_11_7_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix721)
            · exact ok_root_4_11_7_b19_b2
            · exact ok_root_4_11_7_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix723)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
            · exact ok_root_4_11_7_b19_b4
            · exact ok_root_4_11_7_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix724)
            · exact ok_root_4_11_7_b19_b6
            · exact ok_root_4_11_7_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix729)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix727)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix726)
            · exact ok_root_4_11_7_b19_b8
            · exact ok_root_4_11_7_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix728)
            · exact ok_root_4_11_7_b19_b10
            · exact ok_root_4_11_7_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix731)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix730)
            · exact ok_root_4_11_7_b19_b12
            · exact ok_root_4_11_7_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix732)
            · exact ok_root_4_11_7_b19_b14
            · exact ok_root_4_11_7_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix737)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix735)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix734)
            · exact ok_root_4_11_7_b19_b16
            · exact ok_root_4_11_7_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix736)
            · exact ok_root_4_11_7_b19_b18
            · exact ok_root_4_11_7_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix802)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
            · exact ok_root_4_11_7_b19_b20
            · exact ok_root_4_11_7_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix803)
            · exact ok_root_4_11_7_b19_b22
            · exact ok_root_4_11_7_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix880)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix847)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix846)
            · exact ok_root_4_11_7_b19_b24
            · exact ok_root_4_11_7_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix879)
            · exact ok_root_4_11_7_b19_b26
            · exact ok_root_4_11_7_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix940)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix913)
            · exact ok_root_4_11_7_b19_b28
            · exact ok_root_4_11_7_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix973)
            · exact ok_root_4_11_7_b19_b30
            · exact ok_root_4_11_7_b19_b31


end MUB6Joint.Seed0Native.Slab08_00
