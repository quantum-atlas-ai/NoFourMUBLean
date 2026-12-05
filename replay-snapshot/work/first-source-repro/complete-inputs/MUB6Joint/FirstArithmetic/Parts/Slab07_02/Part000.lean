import MUB6Joint.FirstArithmetic.Parts.Slab07_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_2.v).add v.v) T1_7 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1596921898987477802, 1150696100612807386, 2173268302764689730, 13, 1768665615723301426, 378299347988113610, 378298914162829994, 0, 8871948966963738, 7940022584486674] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2462123201373194850, 1624550427605118030, 9, 1652818712023255278, 0, 17, 8873817419646314, 0, 0, 17, 17, 17, 17, 17, 17, 21, 17, 17, 17, 17, 0, 954760433316055362, 567152321229540306] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix33 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1977078125565556346, 2540028030446074354, 0, 0, 2939682772251683050, 9, 3443970859753261754] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix40 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 4285306992569380150, 4608731163360439638, 4609715707504373150, 4609056807378128174, 4607320777168899002, 4320185772011444282, 4609550388997239850, 0, 3905038698296749742, 3634411068860255002, 4553145125776308610, 4608599724926317962, 0, 0, 21, 4610544373284321930, 3493858674422130970, 0, 0, 4610420557942459266, 4609980071012478110, 4609373840103754798, 4610200273574693966, 3726300071099615746] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix66 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 4609495926062447918, 4608502783184399502, 4609601788214787422, 4608687719866436854, 4176763205279002150, 4607706342006468366, 4492526507893201942, 4608450767195274262, 4508108915716877998, 0, 21, 4607206617071987814, 17, 17, 4589174926606071794, 4609163507386798286, 3556007377015635974, 0, 17, 3679447374003001658, 4608006177744049094, 3987903825187311622, 3715474990870894826, 4193453792369833874, 1378108528571415054, 0, 212626818459120006, 951093702531477534, 0, 0, 366510016295915726, 276587664703938734, 6618028559934278, 4340658688021764122, 0, 0, 21, 21, 4610068697930333106, 4609558961984940898, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix109 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 1945562335920976630, 1729389614138364302, 0, 411669660382666766, 16618555611799574, 7057799488323958, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix119 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1389170441001754630, 944052533110996998, 1209545811740475398, 2784960375450245394, 3099983410639149290, 2929084827896387170] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix125 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([9, 3287634896193002010, 2413937689176496178] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix128 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([3473031775394133362, 2783347696579123882, 3110099951598703946] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix131 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3808979652297785350, 0, 3425440186580866226, 4232600346483327062, 0, 3110742691856561802, 4610538003797692710, 3736505305362601210, 13, 13, 13, 4078462097128691330, 13, 4070017195069562886, 0, 4610009440233685230, 4609798703983637222, 4609287676461060790, 3979145273725902854, 3708551562852749718, 4293526426874036230, 4609349759457842530, 4068355747640873846, 4608210983860781630, 13, 3537625805919485958, 4303906321360557538, 4608910220843504938, 13, 3842379719863034878, 0, 0, 5, 13, 13, 5, 2569061692441065506, 0, 5, 2893118556059456874, 5, 3932592451499537110, 5, 3270901955093993234, 5, 4472153593448789298, 2001819245793081154, 1353080997620619842, 2595405991630419418, 1874500198114654722, 2902696779201911090, 3545620845135141178, 2100027624285534650, 2675146758166890890, 2044642784925612986, 1875084743054203706, 0, 4609287822515626022, 0, 4365275694603703458, 0, 0, 2164986006181937158, 0, 1068276062649055010, 0, 1334635339389596914, 969491968860092178, 2335568696920101986, 2588077787120641610, 3071497882662975882, 3091557093626418794, 3380860696205362142, 0, 3547727541522908178, 3120018171663455714, 13, 0, 2272843948345006226, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_2.v).add T3_10.v).add v.v) T1_7 T2_2 T3_10 v L5

noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_2.v).add T3_10.v).add T4_0.v).add v.v) T1_7 T2_2 T3_10 T4_0 v

theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix211 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_4 ([4084771494049700146] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_5 ([3861232395759081042] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix213 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_6 ([3826558540662194982] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_10_0_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_7.l suffix215 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_7.l ([3709817107603415966] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_10_0_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_7.r suffix216 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_7.r ([0, 2931104215026210578, 3881090318784340878, 3791467528275195130, 3129419790139434666, 13, 3538601912840397230, 2822441946718659550, 2516658399452423434, 9, 3925963733365094138, 9, 9, 9, 3263513234712520026, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_10_0_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.l T4_0.r T5_7.l suffix232 = some suffix233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.l T4_0.r T5_7.l ([4331617265597276166] ++ tail) = some tail from by
      intro tail
      rfl) suffix233
  | decide +kernel

theorem ok_root_10_0_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.l T4_0.r T5_7.r suffix233 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.l T4_0.r T5_7.r ([0, 4610637969313415438, 0, 4610122694234833926, 5, 21, 5, 4611050234424615970, 4611225847524488970, 4610385872550708242, 4610306424760813138, 4447783285319032838, 4609737517527667030, 4609410915473645702, 4609076724721787486, 3917171613189325142, 3962621356546531942, 4583277387229495302, 4610202185548407254, 5, 21, 4610689397235074482, 4610697867404662858, 21, 4610059979562575754, 4609736533406818854, 4609481528929047674, 21, 4608997087337563274, 4178146951514186518, 4493640869526856882, 4610052350875427430, 4609876240559973514, 4610201979407204558, 0, 21, 21, 4609787344090113514, 21, 21, 4608768337841013470, 4609779629675520190, 4609524397493617286, 21, 4609181092553695966, 21, 21, 21, 4609392138237084802, 21, 4070460550761538310, 0, 17, 3737984529694517258, 4593254982326936650, 4611427199819990754, 17, 17, 17, 3237391385311642558, 2958572794333472058, 3980458669260865974, 4088975845536981710, 9, 17, 17, 3147899058730345802, 9, 4206121108599425274, 4610899854911194562, 4610899408695339034, 4287361076428753114, 9, 3426647727639856770, 4232431283686900550, 4556989120292816074, 9, 9, 3575450451612943994, 4610830426991534342, 0, 4610653564885476386, 4610591597562324546, 21, 4610094653136152018, 4557454260956652666, 4503480884860618466, 4610943294697366578, 4610898850807342650, 4610645631703941206, 4610592546385707566, 4610130863381364966, 4609937074938831518, 4016733086869856774, 4152289130973954854, 4610996805334749334, 4610978754014593646, 21, 4610314460552873834, 21, 4611119190284617170, 4602111476069517314, 21, 4610564616536155994, 4610350730785071774, 4610218446269965466, 21, 4609743354725409930, 4259689740307858294, 4593289689957917930, 4610653603230417614, 4610552023394690226, 3943661576151711750, 0, 13, 13, 1, 3744061201715961862, 3128589474538881030, 2651225996126191854, 3510955174944923654, 3416239266485911558, 13, 13, 1, 1, 13, 2596276683651137542, 13, 13, 4239702926607671302, 4599366950254395398, 3592398551476961438, 3407786752488726846, 4060323900249669638, 4294282786407170054, 13, 13, 1, 13, 13, 13, 3262905738299424774, 3073482373554700294, 1, 4087143146001793030, 3763996603919565046, 0, 2759817148282872230, 2201670196658831990, 3309023021916741638, 3039040445698777094, 17, 2904116440132096478, 2490101959532462766, 2300199993575911430, 1633698353138016542, 1, 2263775355903836166, 1400047184022508182, 1868359989823172614, 9, 2732795425964098578, 3718771199588606198, 3682878845090349446, 9, 9, 2967192879596610602, 9, 2075029057257226654, 3092402072951279622, 2768134524669714438, 9, 9, 2390504412422525398, 3988881410078842886, 0, 1, 3628320933131452422, 4051183923058229254, 3453449835539345414, 3309660042733752326, 1, 3799879132388528134, 1, 1, 2507276877349195782, 1, 4204790214653018118, 4537994963021561862, 4438607659258404870, 4609480373727355118, 3800086002927817030, 3836316869567963630, 4322252587911016454, 4610517770620129382, 1, 3317054143443304454, 3726511857484922886, 3254812554609086470, 3047726265461403654, 1, 3511086433424224262, 4610246396985697134, 4610132039672083874, 4609568360442946834, 9, 4187369131061339802, 4610395003039261542, 4610315340488672642, 4348748116277682502, 4393476936674042462, 4609569347585982534, 4609024093463470574, 9, 3583487538014201010, 4601212680553504910, 4609982222431470078] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_10_0_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.r T4_0.l T5_7.l suffix451 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.r T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_10_0_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.r T4_0.l T5_7.r suffix451 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.r T4_0.l T5_7.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_10_0_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.r T4_0.r T5_7.l suffix452 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.l T3_10.r T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_10_0_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.r T4_0.r T5_7.r suffix452 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.l T3_10.r T4_0.r T5_7.r ([0, 3354959174372009562, 4296026606740808294, 4134300811866211410, 2760177139556287594, 3746913337140551702, 9, 4548060248356996690, 9, 3944130461481788434] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_10_0_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.l T4_0.l T5_7.l suffix462 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_10_0_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.l T4_0.l T5_7.r suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.l T4_0.l T5_7.r ([2813425951035769758] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_10_0_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.l T4_0.r T5_7.l suffix463 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_10_0_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.l T4_0.r T5_7.r suffix463 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.l T4_0.r T5_7.r ([0, 13, 1, 2534255550957862926, 3056126771623165958, 3136541632868835990, 3924064405786140678, 3020204342375809670, 3780828362347085830] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_10_0_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.r T4_0.l T5_7.l suffix472 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.r T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_10_0_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.r T4_0.l T5_7.r suffix472 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.r T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_10_0_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.r T4_0.r T5_7.l suffix472 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.l T2_2.r T3_10.r T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_10_0_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.r T4_0.r T5_7.r suffix472 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.l T2_2.r T3_10.r T4_0.r T5_7.r ([0, 2804685697413320710, 9, 3425870158171844998] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_10_0_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.l T4_0.l T5_7.l suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_10_0_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.l T4_0.l T5_7.r suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.l T4_0.l T5_7.r ([3452751250374297442] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_10_0_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.l T4_0.r T5_7.l suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.l T4_0.r T5_7.l ([4042828054029058950] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_10_0_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.l T4_0.r T5_7.r suffix478 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.l T4_0.r T5_7.r ([0, 4609727341941208898, 9, 4609875716041647882, 4510112777776743730, 4608636910546150562, 3691160332310406794, 4411674399391359822, 4609480793438512346, 4609146619053631130] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_10_0_7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.r T4_0.l T5_7.l suffix488 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.r T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_10_0_7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.r T4_0.l T5_7.r suffix488 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.r T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_10_0_7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.r T4_0.r T5_7.l suffix488 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.l T3_10.r T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_10_0_7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.r T4_0.r T5_7.r suffix488 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.l T3_10.r T4_0.r T5_7.r ([0, 9, 3988625609703589418] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_10_0_7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.l T4_0.l T5_7.l suffix491 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_10_0_7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.l T4_0.l T5_7.r suffix491 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.l T4_0.l T5_7.r ([2965993608762574514] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_10_0_7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.l T4_0.r T5_7.l suffix492 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_10_0_7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.l T4_0.r T5_7.r suffix492 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.l T4_0.r T5_7.r ([0, 3473924576442745930, 4526812513523917214, 3244996857564579098, 4338755814734651918, 3482799834210951430, 4257426863773222138] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_10_0_7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.r T4_0.l T5_7.l suffix499 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.r T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_10_0_7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.r T4_0.l T5_7.r suffix499 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.r T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_10_0_7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.r T4_0.r T5_7.l suffix499 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.l.v) T1_7.r T2_2.r T3_10.r T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_10_0_7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.r T4_0.r T5_7.r suffix499 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_7.r.v) T1_7.r T2_2.r T3_10.r T4_0.r T5_7.r ([0, 3582994587438630018] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_10_0_7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_2.v).add T3_10.v).add T4_0.v).add T5_7.v) T1_7 T2_2 T3_10 T4_0 T5_7 suffix214 = some suffix501 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_2 T3_10 T4_0 T5_7 suffix215 = some suffix501
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix232)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix216)
            · exact ok_root_10_0_7_b0
            · exact ok_root_10_0_7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix233)
            · exact ok_root_10_0_7_b2
            · exact ok_root_10_0_7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix452)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
            · exact ok_root_10_0_7_b4
            · exact ok_root_10_0_7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix452)
            · exact ok_root_10_0_7_b6
            · exact ok_root_10_0_7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
            · exact ok_root_10_0_7_b8
            · exact ok_root_10_0_7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_10_0_7_b10
            · exact ok_root_10_0_7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
            · exact ok_root_10_0_7_b12
            · exact ok_root_10_0_7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
            · exact ok_root_10_0_7_b14
            · exact ok_root_10_0_7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix491)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix488)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
            · exact ok_root_10_0_7_b16
            · exact ok_root_10_0_7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix478)
            · exact ok_root_10_0_7_b18
            · exact ok_root_10_0_7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix488)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix488)
            · exact ok_root_10_0_7_b20
            · exact ok_root_10_0_7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix488)
            · exact ok_root_10_0_7_b22
            · exact ok_root_10_0_7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix492)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix491)
            · exact ok_root_10_0_7_b24
            · exact ok_root_10_0_7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix492)
            · exact ok_root_10_0_7_b26
            · exact ok_root_10_0_7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
            · exact ok_root_10_0_7_b28
            · exact ok_root_10_0_7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
            · exact ok_root_10_0_7_b30
            · exact ok_root_10_0_7_b31

theorem ok_root_10_0_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_8.l suffix502 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_8.l ([0, 2075156309656738186, 2597419462718134434, 5, 2238287915706956274, 1354816941100899282, 1462275695107053690, 1840437326577735490, 1025127430785866250, 1161339361893021722, 8118722657319794, 3074528223741090226, 2994373425507990258, 1822387743088081242, 2299479032733358226, 1497671019622570738, 1922034110194260362, 593336053729950974] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_10_0_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_8.r suffix520 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.l T4_0.l T5_8.r ([1552267733607914026] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_10_0_8_b2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.l suffix522 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.l ([0, 5, 5, 5, 5, 2931024321331599242, 5, 3610702325573752082, 5, 5, 5, 5, 5, 3736794103283718458, 5, 4609673742229190594, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_10_0_8_b2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.r suffix539 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_10_0_8_b2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.l suffix540 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.l ([0, 5, 4609268104806946698, 5, 5, 4317314082471416546, 5, 4608855491703055578, 4608415550513698714, 5, 21, 5, 4609110457755465442, 5, 4608820023703783018, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_10_0_8_b2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.r suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_10_0_8_b2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.l suffix557 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.l ([0, 3211063155019668330, 5, 4503595234726591226, 5, 17, 17, 17, 2787723811519847910, 2238287091183315098, 1152902041383738638, 1531, 1531, 17, 17, 2589566814172129330, 1531, 4017206903926357166, 5, 4610969202495961938, 5, 17, 3836781014585543514, 3309587180083256694, 3139006457908738586, 2174813883548573134, 1807, 1807, 2508502132120668698, 1814947661394013486, 3373192552023599466, 2688645108891196766] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_10_0_8_b2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.r ([1940187302898703202] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_10_0_8_b2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.l suffix590 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.l ([0, 4610573507779975442, 5, 4609962351491426306, 5, 3881588312956684714, 3354412070569114646, 4178262938846013602, 3745693074824678090, 1531, 1531, 1531, 1531, 1531, 1531, 1531, 1531, 4610226087850383818, 5, 4609777590521243858, 5, 4088358071680068138, 3655788207692315650, 4277073849810987338, 3925590769231088378, 1807, 1531, 4609523130838746794, 4609267658348149122, 4494332948243007554, 1531, 4610463530437388074, 4123810725452999210] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_10_0_8_b2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.r suffix623 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.r ([0, 5, 5, 5, 5, 5, 5, 1841352757273960142, 5, 3002625525639314798, 5, 5, 5, 5, 5, 2849806602834321254, 5, 3547103683282468078, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_10_0_8_b2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.l T5_8.l.l suffix642 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.l T5_8.l.l ([0, 2316754560662549714, 5, 3216770799189652206, 5, 2377271679828263870, 916900336760191090, 3245982477633720410, 2403373215494706458, 13, 13, 13, 13, 13, 13, 2010588950604767822, 1361903479107749178, 2865938628394685858, 5, 4085468548024275878, 5, 2497778153876780426, 1524710149711731186, 3952361213979005934, 1815, 13, 13, 13, 13, 13, 1123546949922023234, 2469718617933808318, 1815] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_10_0_8_b2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.l T5_8.l.r suffix675 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.l T5_8.l.r ([1740715021098293470] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_10_0_8_b2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.r T5_8.l.l suffix676 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.r T5_8.l.l ([0, 4517321531701424182, 5, 3686529480203522054, 3135498886370563298, 4608192683986837590, 4436229311527293734, 1, 2531585939760776198, 2775611549419560998, 2081819712971686790, 1, 3080761211761213750, 4607559799256314710, 5, 4607638315562271678, 4609235213921587666, 3869435237050095386, 4608262451175523158, 4607593940508915194, 3598683964259582358, 3035470128697021626, 3450724882937872462, 2693785894880531498, 4139379166461960198, 3697463574161089270] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_10_0_8_b2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.r T5_8.l.r suffix702 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.l T4_0.r.r T5_8.l.r ([2379601916221986738] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_10_0_8_b2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.l T5_8.l.l suffix703 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.l T5_8.l.l ([0, 963726335696307362, 8470394320099682, 1807, 1531, 17, 17, 1811, 1531, 899466479008089062, 151719407978841794, 1471054196070891974, 1811, 143974446366942190, 8197380136716154, 675249668974891310, 8206391104038354, 2413827652500166598, 216172658469927990, 1807, 1807, 1706660273603258298, 693552711137282858, 1807, 1807, 1264240456257291362, 421900200997128098, 1811, 1811, 945297988046824778, 8470144428935250, 1811, 1811] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_10_0_8_b2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.l T5_8.l.r suffix736 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.l T5_8.l.r ([0, 7779343594519482, 5, 142597104966048754, 5, 8258133094050722, 7849046577249390, 8310729607207914, 7769727498419454, 7348721483614514, 7181304002087570, 7014753869383802, 6882366099159682, 7779231398111594, 21, 7664942569957610, 7392032185502330, 197009538111512030, 5, 1815, 5, 8618523556158926, 8011559532617278, 1811, 7958422733529070, 7322436224731738, 7128544673856426, 1815, 6706478795111454, 7884758568233586, 7576693993925514, 1811, 7391933434514394] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_10_0_8_b2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.r T5_8.l.l suffix769 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.r T5_8.l.l ([0, 1531, 1531, 1531, 1531, 1531, 1531, 1531, 1531, 2308178085954453510, 1531, 3046292834943959046, 1531, 1811, 1531, 2632876122943954950, 1531, 1807, 1531, 1807, 1531, 1807, 1531, 1807, 1531, 1807, 1807, 1807, 1807, 1807, 1807, 1807, 1807] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_10_0_8_b2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.r T5_8.l.r suffix802 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.l.r T4_0.r.r T5_8.l.r ([0, 1531, 5, 1531, 5, 1531, 7611132227542550, 1531, 916730803147251062, 1531, 6319700347148906, 1531, 906370822531635530, 1531, 7136980283607650, 1531, 6626902237051418, 1531, 5, 1531, 5, 1531, 926124832246996806, 1531, 1983819258722786902, 1815, 429297159452498974, 1815, 1622139152613235362, 1811, 7031242722344038, 1531, 1531] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_10_0_8_b2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.l suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.l ([3826250532956149994] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_10_0_8_b2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.r suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.l T5_8.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_10_0_8_b2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.l suffix837 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.l ([4609295527694333922] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_10_0_8_b2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.r suffix838 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.l.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.l T4_0.r.r T5_8.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_10_0_8_b2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.l suffix839 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.l ([0, 4610542755260431194, 5, 4115669939981208458, 3656038895923871030, 3854735364368161562, 2958096767230418494, 4610574288428120514, 3925758702073683294, 9, 2535523141926354510, 4080107755977419378, 3548629803396128358, 4295692174815419282, 5, 4610182922527320618, 4420899402453884350, 4476055044329310962, 4052584360892358206] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_10_0_8_b2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.r suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.l T5_8.l.r ([2696435540454022238] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_10_0_8_b2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.l suffix859 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.l ([0, 4609997458117798434, 5, 21, 5, 4268268960301386362, 3889746689846725634, 4393982722143963578, 4069538831480843034, 4609813349865351282, 4609628151654677466, 4609391112058496954, 4609162070654229018, 4610819711408179514, 4016040993207868430, 4610129347655501874, 4321696430081387170, 4609628666246465810, 4609443553801141194, 21, 4609082948624185962, 4610428482954578354, 4322013088918264886, 4609918353092061386, 4510671692486609650] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_0_8_b2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.r suffix884 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.l.r.v).add T4_0.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.l.r T4_0.r.r T5_8.l.r ([3682379536277707862] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_02
