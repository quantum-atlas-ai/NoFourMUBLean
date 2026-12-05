import MUB6Joint.FirstArithmetic.Parts.Slab07_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_6.v).add v.v) T1_7 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2107875709627137398, 0, 0, 1470075217001254918, 0, 8264410328778274, 0, 1380494229434840538, 13, 13, 13, 0, 954398089980841190, 2156261056095865894, 13, 7838763890826146, 8696201992433086, 1319551148638932678, 2607431211882126974, 3100464466730110134, 2355028734174117422, 0, 2991072172543238142, 0, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix26 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2523820785701657258, 0, 2135992601453525114, 0, 0, 13, 3217575887972769318, 3064648058365336490] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix34 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2749933195880224346, 3442906369743648338, 2704290064191452354, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix39 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3136933953273852494, 4194909613805531814, 3725424887003607494, 3942675781829660846, 3235355210574459606] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix44 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3089476664697964746, 0, 0, 3108388722567600010, 2749221897755363466] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix49 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 1, 1, 0, 4042861547774611462, 4609786858072855286, 4313370928272482486, 0, 13, 2774224845257853786, 2171446829624552846, 2864297219466291858, 2487406562611268378, 1750108807014804474, 297102979836866558, 1044514062498541022, 13, 9, 1670718012011925502, 1958278594192477534, 0, 4026214159515441186, 0, 9, 3745793712331046918, 9, 0, 3466996557383189962, 3400216249908139746, 0, 2877799075470328430, 3381480417035969826, 3530819969071219978, 3566119266198069254, 3566804494373421062, 0, 17, 17, 9, 3503086188318894162, 0, 3854322368903980786, 4132978549989237582, 4611181531684749926, 4610262202608895418, 4602675216020104226, 2922832752495855698, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_6.v).add v.v) T1_7 T2_6 T3_6 v L5

noncomputable def run_root_6_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_6.v).add T4_0.v).add v.v) T1_7 T2_6 T3_6 T4_0 v

theorem ok_root_6_0_0 : run_root_6_0 T5_0 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_1 : run_root_6_0 T5_1 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_2 : run_root_6_0 T5_2 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_3 : run_root_6_0 T5_3 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_4 : run_root_6_0 T5_4 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_5 : run_root_6_0 T5_5 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_6 : run_root_6_0 T5_6 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_7 : run_root_6_0 T5_7 suffix98 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_6_0_8 : run_root_6_0 T5_8 suffix98 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_8 ([0, 0, 13, 2803213267276587014, 2271261166756610702, 2243724998297587742, 1704344174963114806, 1451324559845909902, 1325197382491591358, 3099729983060472446, 1963947666365847370, 1819462751323715002, 6284728406890306, 744026320408435178] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_6_0_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.l T4_0.l T5_9.l suffix113 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.l T4_0.l T5_9.l ([0, 1, 1, 1132879604762329398, 539240083306168358, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 13, 1, 1, 1, 13, 13, 13, 13, 13, 1964893247640305942, 1, 1, 13, 13, 13, 13, 13, 1, 1, 13, 13, 13, 1929137128616399206, 1218333519188742150, 1, 1, 13, 13, 13, 13, 0, 1, 1, 1, 1, 13, 25170019777569502, 1, 1, 1591, 1591, 1, 1, 1591, 1591, 1059339870329463246, 537436808299004086, 1, 1, 1, 1, 13, 7691452253185014, 1, 1, 1871, 1871, 1, 1, 1871, 1871, 159336826453901462, 6970250505969974, 1883836975831539718, 1578154679130103814, 250745823584453102, 21, 1849777900852801542, 1490434639287787526, 979915546066551486, 0, 8390126919705054, 8741532746637926, 7682621268214874, 8020871576814770, 1, 21, 8918011988930638, 369293118885519982, 1, 1, 7639147013751930, 8170598029042946, 7102139611390446, 7620538023936702, 21, 21, 189149476658737854, 441350515019449342, 1, 8793716566585646, 8135541827011914, 8495636506977714, 21, 21, 925168535288016902, 241456445792702470] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_6_0_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.l T4_0.l T5_9.r suffix245 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.l T4_0.l T5_9.r ([0, 0, 1, 1, 1, 17, 1, 2688645634941591742, 0, 1, 7735716940337902, 1, 1595, 1301537934051287206, 1, 1, 484739492075746134, 674703533563450262, 610214994769666454, 772906977257357854, 1, 8135272866243602, 8645085693682686, 1, 1871, 1143911559720633150, 1, 1, 8320244146922538, 153120853419889754, 7594202030580150, 8205023915663806, 1832962775610430222, 1452774512568639494, 1579714496322838534, 1607782311861330534, 0, 17, 8381167944139986, 17, 21, 720573400386708414, 17, 1, 1, 8697818426066234, 288228317555279258, 8073073117258534, 8547632819651390, 17, 17, 17, 153119615863509526, 17, 8891005677872618, 17, 8354272809354258, 8740931690144818, 1089868466918622738, 8213844974158046, 306241986789302798] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_6_0_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.l T4_0.r T5_9.l suffix306 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.l T4_0.r T5_9.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_6_0_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.l T4_0.r T5_9.r suffix307 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_6_0_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.r T4_0.l T5_9.l suffix307 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.r T4_0.l T5_9.l ([0, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 493078187133216578, 13, 15318395459003482, 13, 13, 13, 13, 1379016278108939070, 780420158289453806, 13, 13, 13, 13, 21, 13, 0, 13, 13, 13, 21, 13, 13, 7366451393898322, 13, 6996620950463770, 13, 13, 13, 13, 13, 21, 13, 21, 21, 21, 13, 13, 13, 21, 582437695711511526, 6627450983949458, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_6_0_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.r T4_0.l T5_9.r suffix372 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.r T4_0.l T5_9.r ([0, 547877847117903338, 1327531436315514682, 96594209621598758, 9, 583229344810531074, 8021124660398002, 27019986011052170, 7312812084995490, 8055429491435042, 7348601601673602, 8117864989088338, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_6_0_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.r T4_0.r T5_9.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_6.l T3_6.r T4_0.r T5_9.l ([456460051699155654] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_6_0_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.r T4_0.r T5_9.r suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_6.l T3_6.r T4_0.r T5_9.r ([6935014149563286] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_6_0_9_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.l suffix388 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.l ([0, 1, 4418742769376153606, 3960206181577379846, 1, 1, 4609285991398257326, 4607972418289685690, 4608380998696301658, 4364522549258743886, 3735395755498664158, 3389435976957816870, 1, 4339044208904614970, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_6_0_9_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.r suffix403 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.r ([0, 1, 1, 1591, 1591, 1, 1, 4609857089147892262, 4520408966709621238, 1, 1, 4608943364777341934, 1591, 4094970075755180038, 3834490755007270918, 1, 1, 1, 3003018439884042246, 2724674061060263942, 1, 1, 4340586124108886534, 3773343592068092742, 1, 4501964597753566038, 4466941914338988758, 3501558762227888350, 3344670878670516270] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_6_0_9_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.l suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.l ([3207990901778665478] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_6_0_9_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.r suffix433 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.r ([3163429147648331782] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_6_0_9_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.l suffix434 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.l ([0, 3742500065918215158, 3616654380451578582, 3152528043498795478, 2909421633594093574, 13, 2810606804703045354, 13, 2495002850491917370, 4400024880866428586, 4607260720783664746, 3760513468620395658, 3787534959220257718, 3706470822238693490, 3733492488780916898, 3314657380564223634, 3233592604644304474, 3472996588169155366, 3171849149406155078, 2900687172497477638, 2370018348369694726, 13, 2405880972095760074, 13, 2017973270916072246, 9, 4094905443027007114, 3967679145327727390, 3859847536239964654, 3850586344483465370, 3859646449019373818, 3314657551952234018, 3161535199149188538] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_6_0_9_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.r suffix467 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.r ([0, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591, 1591] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_6_0_9_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.l suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.l ([2819402709343883270] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_6_0_9_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.r suffix501 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.r ([0, 1, 1, 1873505905516945670, 1468586370907602950, 1, 1, 3197563082934693942, 2909965536210653190, 1, 1, 2765218029597631494, 2585073993479111390, 2531030737737495190, 2287836302561898806, 1, 1, 1, 1243635070191161350, 852555887111507974, 1, 1, 2748108602123169798, 2415540961107800070, 5, 1, 2440958916573942342, 1591, 2170742750586744982, 1774926996044369926] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_6_0_9_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.l suffix531 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.l ([4608486835012015046] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_6_0_9_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.r suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.r ([4609048754818921522] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_6_0_9_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.l suffix533 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.l ([4526511707442286598] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_6_0_9_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.r suffix534 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.r ([4608147019100114966] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_6_0_9_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.l suffix535 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.l ([4409032217241761226] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_6_0_9_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.r suffix536 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.r ([0, 4607945798274394242, 1591, 4544138991841097098, 1591, 4463075061076437578, 4607453887238507202, 3769520491856234426, 1591, 21, 21, 4607444180970301322, 4607778046150903690, 4607392082424736458, 4607699670953364234, 17, 4391016733325093138, 4509530350148069546, 1875, 4607769429923222794, 1875, 4346570589333482154, 1875, 3949664442000377770, 1591, 9, 4608881628337859026, 4607953958788528010, 4608362461910841234, 4571820466999847706, 4608191959559793538, 4499103175213263154, 4607444257948109178] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_6_0_9_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.l ([3499304591666983970] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_6_0_9_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.r suffix570 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.r ([0, 3823563043828454278, 3994699400591438358, 3377706715691037198, 3377706381166186614, 3332671208413627882, 3332671071276639602, 17, 2954368660139852758, 4219879561433830802, 4463073537803130106, 3859591325870871382, 17, 3805548730982663954, 17, 3859908036072043054, 3662338338276241822, 3000239074184261726, 3323663914468767026, 1591, 2945361469131543422, 2774224426101174830, 4607250220567016626, 4607662984397689930, 3868958529184330302, 3868599142451218170, 4012713995704243906, 17, 3449764060243195082] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_6_0_9_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.l suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.l ([3065353515333931422] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_6_0_9_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.r suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.l.r ([3021789490394771462] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_6_0_9_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.l suffix601 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_6_0_9_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.r suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.r T5_9.l.r ([2461773233598894086] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_0_9_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.l suffix602 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.l ([2163676151463408658] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_6_0_9_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.r suffix603 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.l T5_9.l.r ([0, 1871, 1871, 1308993016362315782, 936007207743057926, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1871, 1229480645646300186, 1256501660137424194, 845961980576526550, 504400248613679374, 170617597315679858, 1871, 7585743165346390, 1871, 2669550237234837282, 2454335507705976594, 2191979303959262022, 1787556142835036918, 2335611985894893834, 1879, 1560641221519471754, 1871] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_6_0_9_b8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.l ([1838453661743706230] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_6_0_9_b8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.r suffix637 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.l T3_6.l.r T4_0.l.r T5_9.l.r ([0, 1, 1, 672614288820219910, 223010270794510342, 1, 1, 5, 1912096104208396398, 5, 1847222366749323590, 1871, 5, 1244394570792194054, 1, 79053617843122182, 7619919541227862, 1, 1507528360866083174, 1370996993819669054, 1871, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_6_0_9_b8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.l suffix659 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_6_0_9_b8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.r suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.l T5_9.l.r ([4042729467351070066] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_6_0_9_b8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.l suffix660 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_6_0_9_b8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.r suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.l T4_0.l.r T5_9.l.r ([3654636898317496886] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_6_0_9_b8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.l suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.l ([3244125447355725658] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_0_9_b8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.r suffix662 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.l T5_9.l.r ([0, 9, 1875, 4140489683522024722, 1875, 3654005377686907466, 1875, 4040088156953384858, 1875, 9, 9, 4608573670417774474, 4609118319683303322, 9, 4077527790598138682, 4463619451856664938, 4599105088562141666, 9, 9, 5, 3210077476671714682, 9, 1875, 3154299083988342722, 1875, 9, 4006480239725713354, 9, 9, 3762521634841352602] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_6_0_9_b8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.l ([3116850590773146630] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_6_0_9_b8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.r suffix693 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_6.r.r T3_6.l.r T4_0.l.r T5_9.l.r ([0, 3028460688969298590, 3260692529460278246, 1875, 2315630821916012982, 4059292103870510250, 4129807662549964442, 4364073312322582066, 3395957843671643070, 5, 1879, 3545829566226364050] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_6_0_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_6.r T3_6.l T4_0.l T5_9.l suffix387 = some suffix705 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_6.r T3_6.l T4_0.l T5_9.l suffix388 = some suffix705
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix434)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix432)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
            · exact ok_root_6_0_9_b8_b0
            · exact ok_root_6_0_9_b8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix433)
            · exact ok_root_6_0_9_b8_b2
            · exact ok_root_6_0_9_b8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
            · exact ok_root_6_0_9_b8_b4
            · exact ok_root_6_0_9_b8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix501)
            · exact ok_root_6_0_9_b8_b6
            · exact ok_root_6_0_9_b8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
            · exact ok_root_6_0_9_b8_b8
            · exact ok_root_6_0_9_b8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
            · exact ok_root_6_0_9_b8_b10
            · exact ok_root_6_0_9_b8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix536)
            · exact ok_root_6_0_9_b8_b12
            · exact ok_root_6_0_9_b8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
            · exact ok_root_6_0_9_b8_b14
            · exact ok_root_6_0_9_b8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix601)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix600)
            · exact ok_root_6_0_9_b8_b16
            · exact ok_root_6_0_9_b8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix601)
            · exact ok_root_6_0_9_b8_b18
            · exact ok_root_6_0_9_b8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix636)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
            · exact ok_root_6_0_9_b8_b20
            · exact ok_root_6_0_9_b8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix637)
            · exact ok_root_6_0_9_b8_b22
            · exact ok_root_6_0_9_b8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix661)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix660)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
            · exact ok_root_6_0_9_b8_b24
            · exact ok_root_6_0_9_b8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix660)
            · exact ok_root_6_0_9_b8_b26
            · exact ok_root_6_0_9_b8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix692)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix662)
            · exact ok_root_6_0_9_b8_b28
            · exact ok_root_6_0_9_b8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix693)
            · exact ok_root_6_0_9_b8_b30
            · exact ok_root_6_0_9_b8_b31

theorem ok_root_6_0_9_b9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.l suffix706 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.l ([0, 1, 1, 1595, 3148011920391643414, 1, 1, 3962195709850018622, 3656100469055063050, 1, 1, 4610424949044330782, 4133499621674853418, 3673073029546913798, 3538589065373855870, 1, 17, 2526515488954868286, 2499493753994552190, 1, 1, 3426645586041926706, 13, 1, 1, 3710504303625946210, 3372804700795036986, 3093062555140739302, 2877074491147620990] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_6_0_9_b9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.r suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.r ([3719476320134865590] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_6_0_9_b9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.r.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.r.l ([3200037568195264518] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_6_0_9_b9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.r.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.l T4_0.l.r T5_9.r.r ([3353836202970742790] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_6_0_9_b9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.r.l suffix738 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.r.l ([0, 1591, 1595, 1591, 1595, 1591, 1595, 1591, 1595, 1591, 1595, 1591, 1595, 1591, 1595, 1591, 1595, 1595, 1595, 1871, 1883, 1595, 1595, 1871, 1883, 1595, 1595, 1875, 1883, 1595, 1595, 1591, 1595] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_6_0_9_b9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.r.r suffix771 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.l T5_9.r.r ([0, 2886803829671351190, 2138476371400105990, 2390301087627220690, 1714299315311117054, 9, 4611320995843266026, 4125064169102333562, 3646855777229930638, 3417506447500075670, 3641641535834953470, 5, 1595, 3272807440810480730, 2256299821094167874, 2418429235939354050, 1616788400216801614, 1914025837999415982, 1742890413096023802, 2094170780295624514, 900382903682630294, 1337565803533419382, 3391206161999439578, 3292126936089012002, 1883, 2724312744074437706, 1595, 3238084427888220514, 1595, 2499493583699956946] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_6_0_9_b9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.r.l suffix801 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.r.l ([0, 1, 1, 1370337795715383534, 1388993810798993798, 1, 9, 2712488334704480262, 2614059521453039622, 1, 1, 1591, 1883, 2054027062308556918, 1946643903426617622, 1, 1, 673141432502894678, 754821411140895006, 1, 1, 2191055295885168646, 2092652815111794694, 1, 1, 1591, 1883, 1496367443410874374, 1424995463625568438] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_6_0_9_b9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.r.r suffix830 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.l.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.l T3_6.l.r T4_0.l.r T5_9.r.r ([0, 1, 9, 2623690723822354438, 2714325202567069766, 9, 2280661826408530502, 9, 9, 1, 917451911171727782, 9, 9, 2102297130049835014, 2237642510109950342, 1, 1883, 1822916276564058726, 1461578002187788606, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_6_0_9_b9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.r.l suffix850 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.r.l ([4609843654900552742] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_6_0_9_b9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.r.r suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.l T5_9.r.r ([4042701951847269882] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_6_0_9_b9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.r.l suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.r.l ([4608906537584816294] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_6_0_9_b9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.r.r suffix853 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.l T4_0.l.r T5_9.r.r ([3798962214974211006] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_6_0_9_b9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.r.l suffix854 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.r.l ([0, 1595, 1595, 1875, 1887, 1595, 1595, 1591, 1595, 21, 21, 4608191016072669058, 4608661130551035770, 4608086372813097786, 4608521418841475922, 4607347510248204618, 4607857237226629466, 1875, 1875, 1875, 1875, 1875, 1595, 1591, 1595, 4609312177527187954, 4609786685748693522, 4608880826047694738, 4609469520320087954, 4608644537636293578, 4609163034921159674, 1875, 1875] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_6_0_9_b9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.r.r suffix887 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.l T5_9.r.r ([0, 4610068118743820450, 21, 4609715700647347370, 4123845910471591274, 4609356730449820426, 4519900000859200202, 1595, 4609549271170430810, 21, 21, 21, 21, 21, 21, 4608432900542957914, 4609030575558289738, 4196567607980722394, 3890463571201960114, 3547649040431031770, 3372224159401707074, 1595, 4566179582968863698, 1595, 3737015729511303098, 4610261202585283098, 21, 4168609226771777442, 13, 4609699128720575494, 4610208855719967738, 1887, 4537913192509426106] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_6_0_9_b9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.r.l suffix920 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.r.l ([0, 4283096147238277126, 4094867827183693830, 3207070500525821958, 3063570566733017094, 1591, 1887, 2900325250353832630, 2882424823759241534, 4607469634221986938, 4608023174237426738, 4066756368017248766, 4400127439527612422, 3976685242188031706, 4336972748881774194, 3458771328577635594, 3598382539517805610, 3536935992474726606, 3308087447907832142, 2784641886751485958, 2632152281499054086, 1591, 1883, 2567119918507913222, 2333917273396867238, 4608242723738964966, 4149706423514035306, 3743376078115172814, 3689917058666983726, 1875, 1887, 3517317565489066958, 3769518213423780326] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_6_0_9_b9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.r.r suffix953 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.r.r.v).add T3_6.l.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_7.l.l T2_6.r.r T3_6.l.r T4_0.l.r T5_9.r.r ([0, 3969659197065224270, 3610039729701462558, 3010111843423440902, 9, 1887, 3609187411123880798, 2757159181993279950, 9, 4608660264226448382, 4195015099333133474, 4265828064467447814, 13, 4607601481898599954, 4608379322231358970, 3931648268411151038, 3878404954899604166, 3029392036557996782, 13, 2578706679348137990, 13, 1883, 1887, 2253674420880101742, 2290336115689521654, 3699935799185122610, 13, 3307823565217608366, 13, 1887, 3861951036979816058, 3662354544995127718, 3298605260350546750] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_6_0_9_b9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.l suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.l ([2688645126551290782] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_6_0_9_b9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.r suffix987 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.r.l.v).add T3_6.l.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_7.l.r T2_6.r.l T3_6.l.l T4_0.l.l T5_9.r.r ([2652598196884440434] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_06
