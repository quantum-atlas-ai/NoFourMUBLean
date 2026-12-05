import MUB6Joint.FirstArithmetic.Parts.Slab03_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_10.v).add v.v) T1_3 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([4035116146003810178, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2877769382897566746, 1931408184525012998, 3475965279976990690, 3129619118326367190, 2255711080722464774, 0, 0, 0, 0, 7427532918704330] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_2.v).add v.v) T1_3 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix12 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2282854427866841414] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix13 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([130612788902775450, 1896024045422705370] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix15 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 2846282907404839730, 2495002394545138514, 3967679566688165206, 3627502914316016346, 0, 21, 0, 13, 13, 17, 1243001964727416978, 2125707079064300042, 6134611263154578, 500823145933236994, 4899310318745970, 1351088312842480234] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_2.v).add T4_4.v).add v.v) T1_3 T2_10 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix32 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([0, 2900326600516397722, 2353561810357410194, 2335006176462235994, 0, 13, 13, 2891319024357026090, 3386715206244215354, 3233592844726044650, 3769521508911475026, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2495002334793124338, 3053448920137124658, 0, 13, 13, 13, 13, 17, 13, 17, 17, 17, 13, 3170762833555900050, 13, 17, 17, 17, 3463276168552171234, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3571363100019173994, 13, 13, 13, 13, 13, 13, 13, 4318960388571503942, 0, 3832660036348896602, 3028103397444888450, 3388602250201114994, 3769521560841553458, 4292247100262484138, 4608193776432275982, 21, 13, 13, 13, 4022215616916302926, 13, 4284941861459595350] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix117 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([4365284402293382710] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix118 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([0, 7119507326834242] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix120 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_11 ([0, 853014311775532378, 13, 2152729380683450322, 0, 13, 13, 13, 7735473970185858, 13, 21, 13, 7339787751916634, 7137975442515338, 0, 13, 13, 13, 13, 13, 13, 0, 863732351147835582, 0, 1408302867691201562, 1975483741402687178, 0, 13, 1721531741760500094, 5462200494663538, 501346514265772830, 1549246749199446414, 0, 13, 13, 13, 13, 17, 17, 2702167995071710314, 2927347950267451002, 608548897889355994, 1324559665637247490, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 959275017876243962, 1013318582461065026, 1999606857914863702, 2135014085071856350, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 17, 2125707243179255090, 0, 13, 13, 17, 13, 17, 17, 17, 17, 17, 17, 2765217969375724770, 2927347985063167386, 17, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 13, 13, 2414316427489173774, 2855440492095251430, 0, 1803809691532214278, 0, 2064588165073395990, 0, 13, 13, 13, 13, 13, 13, 13, 3608839051750523062, 13, 4123110558413602822, 4303597891053789518, 13, 13, 13, 13, 13, 13, 13, 2849137119072059398, 3380527453988012206, 2954774263421333510, 0, 4283388456835559430, 4607735968272580726, 17, 3958671998941515910, 4382010947308126462, 4248084903548149766, 4608496349102252126, 17, 17, 4382238156204158982, 4607444740172148886, 13, 13, 13, 1, 13, 3877642154611040262, 4066758442065838214, 4211788023855603718, 3860960650296410118, 13, 13, 3450707144982962182, 2604430783855780318, 2956915562583130118] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix32 = some suffix301 := by
  have h12 : allH [] run_root_2_4 suffix301 = some suffix301 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

theorem ok_root_2_5 : run_root_2 T4_5 suffix301 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix12 = some suffix303 := by
  have h12 : allH [] run_root_2 suffix303 = some suffix303 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix303 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4098282343310269102, 0, 17, 3562354471052594066, 3026426218634627698, 3742498455971302258, 3715476111361395362, 17, 3895620079225932434, 0, 17, 17, 17, 17, 17, 17, 3688455363815344994, 17, 0, 17, 21, 17, 21, 17, 17, 17, 17, 4211111012864104938, 3922642330377955690, 0, 21, 4607963468803693686, 4607804143159176050, 5, 3443725610386463170, 0, 17, 17, 0, 3080469603015830002, 3796541823046839122, 17, 3976684941229591146, 0, 17, 17, 17, 3517319020156217498, 17, 17, 17, 17, 17, 17, 17, 3404728931006236962, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 17, 17, 3697463323807557482, 17, 17, 17, 0, 3904628613711448666, 21, 17, 21, 21, 21, 3724484603240696602, 4120801421544483458, 4608008015546293130, 17, 4535131870422088602, 3796541626166217074, 4607470861775334058, 21, 21, 21, 4129809059807549858, 4544140371227474042, 17, 4607409899838904770, 4003707613095577602, 4607656104259369146, 0, 3544340678176253482, 21, 3481290081856562858, 3886614168075364322, 4327966953133851470, 21, 17, 3580368887145154514, 21, 3850585797247804310, 4291938723493750042, 21, 3787534831083079178, 0, 21, 4607366162657397098, 21, 21, 4156829613242296474, 21, 21, 21, 4607718402340738754, 21, 21, 21, 17, 0, 17, 21, 21, 21, 17, 21, 21, 21, 17, 4255908126942497394, 17, 4517116853555694042, 17, 17, 17, 4418037181061548330, 21, 21, 21, 21, 21, 21, 17, 4391016691607382290, 17, 21, 17, 17, 21, 3891855399266676742, 0, 21, 3859591677486688322, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 3625405652804126410, 4607603422651406514, 4553807115404177414, 4608122297583580802, 4309951769499543698, 4607453227881096786, 0, 21, 4607998464029891586, 4607937097096961110, 0, 21, 21, 21, 21, 4608147285158685450, 21, 4608041092428401250, 21, 21, 21, 21, 5, 21, 21, 21, 21, 4608934208856677178, 0, 21, 21, 21, 21, 21, 21, 21, 4608969281459116874, 4608486382028314786, 21, 4321135450921114726, 0, 0, 17, 17, 17, 17, 17, 0, 3314656827302118690, 1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix523 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 4255907006133299634, 4472079771083803050, 4300943169952377306, 0, 21, 4608022967868115514, 4609346573632912074, 4176297013004323042, 4608503390585616338, 0, 0, 4607240519425575258, 4472079938671135178, 4544137532876728650, 4409030231308871666, 0, 21, 0, 21, 21, 21, 21, 4608145967242275234, 21, 21, 21, 13, 13, 13, 21, 21, 21, 21, 21, 21, 21, 21, 4609100368735177282, 0, 21, 21, 21, 21, 21, 21, 21, 4609346504721017290, 4347442594928896202, 4131859150887921962, 4284717655688038426, 4123089446153095322, 4608494473999116106, 21, 21, 21, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix582 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 4151228526187716614, 4188343862685869054, 3773265753918713862, 0, 0, 4312814389099155462, 4610740461348802574, 0, 4141317075571437574, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_6.v).add v.v) T1_3 T2_10 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix593 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([4178685785227686758] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix594 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([0, 0, 4411920002919821318, 4610148738037878830, 3907332427230761766, 4078557062331798302, 3808604642157473798, 4006798210003759110, 4042906308720398342, 4205123778809065478, 4610297558612824590, 4015638102137828506, 4421616686696148998, 4466828604176134430, 0, 4610254153756995758, 4078653690505950086, 4033925240641933318, 4187307103313473542, 13, 4123829754253145386, 4610987172109447278, 4512075139746763262, 3556924519144134082, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

noncomputable def run_root_6_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_6.v).add T4_9.v).add v.v) T1_3 T2_10 T3_6 T4_9 v

theorem ok_root_6_9_0 : run_root_6_9 T5_0 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_1 : run_root_6_9 T5_1 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_2 : run_root_6_9 T5_2 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_3 : run_root_6_9 T5_3 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_4 : run_root_6_9 T5_4 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_5 : run_root_6_9 T5_5 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_6_9_6 : run_root_6_9 T5_6 suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_6_9_7 : run_root_6_9 T5_7 suffix620 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_7 ([0, 4132345197637324806, 4402517177584103430, 4230914396906516486, 4159376028876542238, 0, 4249606308148703326, 4321593473312936054, 4222320956786659334, 4339291367436283910, 9, 9, 4096273201132490942, 4177223610856181958, 1, 4105517345537388550, 1, 1, 9, 3970471178081300646, 3961261892343951366, 4015199517584723974, 4240651576214368678, 4348667495447892422, 21, 4609568591110869158, 9, 4123356079489954318, 4231328026848334382, 4375961754966413318, 4502009647690469382, 4276566084648464390, 4420558032932802566, 9, 4024593143309849102, 4285670358259118150, 4384635097772863582, 0, 4284923240409976838, 3942781473155829766, 4609199730687389918, 4384133626903801862, 4258297183523057670, 4411199599817142278, 3871294620708155398, 3781416373720322054, 0, 3718392667344072710, 1, 1, 4096782387247452166, 1, 1, 4051931451987783686, 4087942545126494222, 3961534210634854406, 4015489367932162054, 3610648928979341318, 1, 0, 1, 3970040222043856902, 1, 4609787626264072566, 0, 4411805447434285838, 4339501983698293646, 4475190025032986966, 4610227464729743750, 4609831864326418774, 4105780635228115814, 4384898645555753438, 4528890490760925710, 4610130544681641026, 0, 4609471825857823198, 4258946514584547334, 4169468670074847238, 0, 4430400207921287174, 4583504779702489094, 4357991019731660806, 4529013267392393222, 17, 4196204291107983806, 4457281600655372294, 4610306999026282510, 4052146115191312390, 1, 17, 3943968000778911750, 3988959819052716038, 4610697209958396494, 4610288475578524222, 4421669385290322814, 4610517315277914886, 17, 4610706195675615302, 17, 4611110884212605142, 0, 4519557759908175878, 4609770841707511814, 1, 3979495592843485190, 4610016342385574758, 4610544056678850854] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.l T4_9.l T5_8.l suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.l T4_9.l T5_8.l ([4582564354183090182] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_6_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.l T4_9.l T5_8.r suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.l T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_6_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.l T4_9.r T5_8.l suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.l T4_9.r T5_8.l ([4509820905990516742] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_6_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.l T4_9.r T5_8.r suffix730 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_6_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.r T4_9.l T5_8.l suffix730 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.r T4_9.l T5_8.l ([0, 4384547068123263118, 4447184227283668998, 9, 4240106879872028894, 4302858233262412046, 5, 4096044082620829702, 3961393575722725574, 4042062794272968710, 4068811730358718470, 4438651415395979774, 4537580918998037078, 4609366169453179214, 4609075786882093574, 9, 9, 4330240015573725798, 4447052053599376078, 4610025532555939870, 5, 4573513191442026502, 4609269172281036926, 4042554645002195534, 4051456145111913126, 4483538273225420926, 4609339875370184878] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_6_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.r T4_9.l T5_8.r suffix757 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.r T4_9.l T5_8.r ([0, 4608829504599568790] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_6_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.r T4_9.r T5_8.l suffix759 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_6.r T4_9.r T5_8.l ([0, 4419705812452487174, 4005568019558526982, 4068178695682404358, 21, 4608882968443941278, 17, 4573003259026067462, 4608636137575329958, 4591009290452774918, 4608513429885857990, 4608254435207848014, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_6_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.r T4_9.r T5_8.r suffix772 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_6.r T4_9.r T5_8.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_6_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.l T4_9.l T5_8.l suffix774 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.l T4_9.l T5_8.l ([3952280223486042118] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_6_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.l T4_9.l T5_8.r suffix775 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.l T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_6_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.l T4_9.r T5_8.l suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.l T4_9.r T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_6_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.l T4_9.r T5_8.r suffix776 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_6_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.r T4_9.l T5_8.l suffix776 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.r T4_9.l T5_8.l ([0, 1, 5, 3627863450211086342, 5, 4150781473478643718, 5, 4123320303410769926, 4195175458556784646, 4078908811563937838, 5, 4051386129091825670, 4087186098902159366, 1, 1, 1, 3511587209137860614, 5, 3520128482198917126, 3416387249568665606] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_6_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.r T4_9.l T5_8.r suffix796 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.r T4_9.l T5_8.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_6_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.r T4_9.r T5_8.l suffix799 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_6.r T4_9.r T5_8.l ([0, 1, 3600103247436828678, 1, 4248655988018884614, 4041833890417086470, 4113451637009649670, 4095235366807470086, 4256630531425341446, 1, 3483325870132850694, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_6_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.r T4_9.r T5_8.r suffix812 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_6.r T4_9.r T5_8.r ([0, 4274776286871425030, 17, 3433240822302601222] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_6_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.l T4_9.l T5_8.l suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.l T4_9.l T5_8.l ([4609620260280226502] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_6_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.l T4_9.l T5_8.r suffix817 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.l T4_9.l T5_8.r ([4608968280725820802] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_6_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.l T4_9.r T5_8.l suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.l T4_9.r T5_8.l ([4608820117096063718] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_6_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.l T4_9.r T5_8.r suffix819 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_6_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.r T4_9.l T5_8.l suffix819 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.r T4_9.l T5_8.l ([0, 4546825294936609622, 21, 21, 9, 9, 4492457082052801502, 4609286600645637258, 4610112918086177318, 4609971914452497126, 4609638178649002502, 4609391664907440862, 4177785246549570494, 4249763400872522810, 4609770351427351182, 4609488618937242486, 13, 21, 21, 4421181245077222706, 13, 4609919172345750786, 4609663763752125954] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_6_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.r T4_9.l T5_8.r suffix842 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.r T4_9.l T5_8.r ([0, 4608872952555156922, 4609021928625501166, 4357699858916308226, 4609066063126607026, 4609302711906662234] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_6_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.r T4_9.r T5_8.l suffix848 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_6.r T4_9.r T5_8.l ([0, 21, 4608548012970362090, 21, 4608758647389946646, 4609146164467368630, 4608688553141978062, 21, 4607717032348583090, 21, 21, 4608907639779739306, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_6_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.r T4_9.r T5_8.r suffix861 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_6.r T4_9.r T5_8.r ([0, 4608015377521300810, 4608335529038678066] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_6_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.l T4_9.l T5_8.l suffix864 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.l T4_9.l T5_8.l ([4583143664266776582] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_6_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.l T4_9.l T5_8.r suffix865 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.l T4_9.l T5_8.r ([4015249345526068070] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_6_9_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.l T4_9.r T5_8.l suffix866 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.l T4_9.r T5_8.l ([4555348504757694470] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_6_9_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.l T4_9.r T5_8.r suffix867 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.l T4_9.r T5_8.r ([4608590350531088870] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_6_9_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.r T4_9.l T5_8.l suffix868 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.r T4_9.l T5_8.l ([0, 4610446955032195206, 4610341054183076142, 4609919507781496934, 4609681730028622118, 4241231207820980750, 4304263593806541430, 0, 4241134811575218230, 4340134666741641246, 4429758411218333702, 4537695122715430918, 3718770289056190918, 3745738972823466438, 4249869778656260102, 4330793679875477510, 3880926126741843974, 3916884409021427718, 4024522534794186758, 4078451243733233670, 3538824301953872054, 3547804975490756782, 3799589084179468294, 3817497800765763590, 4610583143873253910, 4610446624177058430, 21, 4609813585322971894, 4052189897324557182, 4133210478224020390, 4610288848553063038, 4610112720685265654, 4484737475339268326, 4610793992391332070, 4610209589696409878, 4610042275101495686, 3872274653598126742, 3926308812515545782, 4610618719078928566, 4610455742401032494, 0, 4385029753829060702, 5, 4609550234932695110, 4609312585995235550, 3826724438070342086, 3952710672285954502, 4456700766467338246, 4465435089488048294, 3988853861782597638, 5, 4177371942736261126, 4312277432531734534, 3574756024155893942, 5, 3880398498826096646, 3997280768249294870, 4610279318180442870, 13, 4609611125019030382, 4609399864348070894, 4259245026509968326, 4457297521990767582, 4609892616689251206, 4609628536556631074, 4610617847368823142, 13, 4609839771864674830, 4609610884664709798, 4025352515003142854, 4169361806415885038, 4610226773600948686, 4609945041194709638, 4106215432752934918, 4160284591451197446, 4114734749924405254, 4204665678733914118, 4025537701309272070, 3917494788324061302, 0, 1, 3493599009870385158, 1, 1, 3228216819923529734, 3183163102640082950, 3380807241714536454, 3353715172185780230, 1, 1, 2741828146419200006, 1, 1, 4151638422080688134, 4214670962718568454, 4340169722977161222, 4430144718067208198, 3620328298602131830, 3629361637028032902, 4124370954744205318, 4169345112137715718, 17, 3602181813180289030, 1, 1, 17, 3228884558338297862, 3502883346234839046, 3462315567715217414, 0, 3520558880415100934, 5, 3700122530019315718, 3790036021186048006, 3156070981588480046, 5, 3353600685613191174, 3416492570425798662, 1, 1, 1, 2687767229897781254, 5, 2867308906491219974, 2876192814515580934, 4214538780956160118, 13, 4574110067719868422, 4609892316641783966, 3674397319786131854, 3629123623110832718, 4277316797578801158, 4250000238942613734, 3638183964289437702, 13, 3871663317713457158, 3979599883265609734, 3111614840251085006, 3057351527908766102, 3453246529622233094, 3520672628639518726, 13, 13, 4610085899352412934, 13, 4565810480609088494, 13, 4610323427770721254, 4610076639218464010, 13, 13, 4610543107391451406, 4610349061087908350, 4539580050231112134, 13, 0, 4611259670084342358, 13, 4610508017185473238, 4610358226078098270, 17, 4152112272811447306, 4611004910021870342, 4610881395537032102, 17, 4422521644409204958, 4610899503337304246, 4610784827895165238, 17, 17, 17, 4611664127238623414, 17, 13, 4610507381894628866, 13, 17, 13, 4448681225911248626, 4160164977050904506, 17, 17, 13, 17, 17, 3989375636851754706, 0, 13, 13, 13, 13, 13, 13, 4457477318808540322, 4177880308356511162, 13, 13, 4610599766566719958, 13, 3593868177894470542, 13, 4196813898096489126, 3881060547360494658, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_6_9_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.r T4_9.l T5_8.r suffix1082 = some suffix1125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.r T4_9.l T5_8.r ([0, 4609320691105853990, 5, 0, 5, 4474151828954542430, 5, 5, 5, 13, 13, 4609355686117545146, 13, 5, 13, 5, 4609619362708206414, 5, 5, 4339526806038867974, 5, 0, 5, 5, 5, 5, 13, 5, 4231642544024318438, 5, 13, 5, 3529354102158913790, 5, 5, 13, 13, 13, 13, 13, 13, 3565206041743312442, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1125
  | decide +kernel

theorem ok_root_6_9_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.r T4_9.r T5_8.l suffix1125 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.r T3_6.r T4_9.r T5_8.l ([0, 4609356876154466438, 4608996013270749542, 0, 4609313273357160470, 4609093242337824902, 21, 21, 4438370293260701702, 4555208676699648006, 4608786066435727446, 4608469295627550950, 1, 4276002912182947846, 1, 4527509849628336134, 3970127968183930886, 4023977546679087110, 4185641310183235590, 4284403774084997126, 21, 21, 21, 4609603046126322446, 4609365371398120350, 21, 21, 4609558971528569270, 4609356498348122678, 21, 21, 4609805424951927166, 4609567724479111694, 4609058084246291038, 4608758845519766270, 0, 4608855610563481870, 4608609174114546094, 4608209347463119350, 17, 4608961438134259822, 4608644590037635366, 4608130500252246414, 4607778493565919822, 4401857265241772038, 4581693206826561542, 4608262252954320982, 4607971827467133198, 4113794315211698182, 4275598257527844870, 4428109849555894278, 4607752294399889462, 21, 4608758046522115210, 21, 21, 4609101308428600370, 4608819653289805018, 4608353967693628690, 4608041543417513402, 4609118832222429894, 4608872374307062630, 4608459435103675294, 4608190999840654394, 4609286026390672054, 4608969135373751158, 4608424405258077110, 4608067957600740474, 4608574866099421550, 4607840160823419582, 4159278474628907014, 4294087138824278022, 0, 1, 1, 1, 1, 3528740063619002374, 1, 1, 1, 4564707839245770758, 4609541327979327574, 1, 4608811579346526558, 4366822374712000518, 4474715011342815238, 4609199053704962118, 4608864622058381526, 1, 1, 1, 1, 931, 1, 4023652100929519622, 0, 1, 4014512556175912966, 1, 1, 3555559248290476038, 3636368800409448454, 3806951896748335110, 3932643556555059206, 1, 1, 3082646180706258950, 1, 1, 4609286035333042414, 4609013141919142310, 4608521136704651774, 4608235083510956726, 931, 4609171471325401350, 4608477370937565590, 4608068095232836222, 4141131902955442182, 4293981328136007686, 1, 4608252882048573534, 931, 931, 4122344084568973318, 4310954034739380230, 4167644366999224326, 4373960947021750278, 21, 4609188724443120730, 0, 21, 21, 21, 21, 21, 21, 4609883804207916322, 4609672466248525258, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 4609232532941268810, 4608977266064771042, 21, 21, 4609250116764050882, 13, 21, 21, 4609417139267643002, 4609135432606033706, 4608652283630864186, 4608335418375342066, 21, 21, 21, 21, 21, 4447401395453970778, 13, 21, 21, 21, 4608129350080603922, 4609910218752164190, 4609566741988385390, 0, 4609831070859699054, 4609646138350855166, 21, 4610138942411735982, 4609927544347984994, 4609365286420489322, 4609083571202458930, 4610077486010122646, 4609883718778733094, 4609110079875113750, 4610526112171704670, 4610341020824625662, 4609559023880831606, 4609250886082716470, 21, 4610190972039169850, 4573968377749178378, 21, 4609970949857478106, 4610525223557268986, 4484204248491140858, 4609452273088743322, 0, 4609417216795354266, 4609170720250463554, 4608731517288473938, 4608458649635988994, 4609663344006636842, 4609355171806889474, 4608757862651209234, 4608396956859762418, 4609645949632570062, 4609372987541160846, 4608828377525232590, 4608520282592937098, 931, 931, 4608872323756196898, 4608432158726374714, 13, 13, 21, 21, 4294472522228631746, 13, 4608985771071990146, 4482612156819622458, 13, 13, 4609029957712652090, 13, 4132598022416484346, 13, 4609135244733466802, 4347636109599336850, 4609233663498134358, 4608371028624098610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_6_9_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.r T4_9.r T5_8.r suffix1357 = some suffix1437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_6.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.r T3_6.r T4_9.r T5_8.r ([0, 4608485539605344902, 0, 17, 4608327741961941494, 17, 17, 4608441954109755574, 17, 4527377375263805446, 5, 4607391431507767606, 17, 4608520427632665874, 17, 4608529223532815738, 17, 17, 17, 4608625929276597254, 4607935767281943770, 4608643469738628154, 4608335434927445242, 4607733508732347722, 17, 4463072571788203450, 17, 4509740513774432262, 0, 4185350086034206726, 3798163929477861382, 5, 4148297189068918790, 17, 3172462914916880390, 3441724877964480518, 4608731473887040110, 4607944623655650166, 4608775359695409686, 4608405692145455918, 4607672005052539782, 4607337521807631490, 4545830715890610182, 9, 4095664374457028614, 4419404075964035150, 4607487519459692606, 4508108951450079758, 3994961724775068438, 4093778618703733350, 13, 4608545982947977114, 4139630499291982218, 4580166085640087866, 13, 0, 13, 4608198984687814306, 4464923212981561058, 13, 4608040466252777410, 4607723618122655858, 13, 9, 4212967924621403522, 13, 4607996417466746450, 4607609123329189706, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3406102312407181482, 4400083210363209746, 3535330637921765906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1437
  | decide +kernel

theorem ok_root_6_9_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_6.v).add T4_9.v).add T5_8.v) T1_3 T2_10 T3_6 T4_9 T5_8 suffix727 = some suffix1437 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_10 T3_6 T4_9 T5_8 suffix728 = some suffix1437
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix816)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix774)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix730)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix729)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix729)
            · exact ok_root_6_9_8_b0
            · exact ok_root_6_9_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix730)
            · exact ok_root_6_9_8_b2
            · exact ok_root_6_9_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix759)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix757)
            · exact ok_root_6_9_8_b4
            · exact ok_root_6_9_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix772)
            · exact ok_root_6_9_8_b6
            · exact ok_root_6_9_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix775)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix775)
            · exact ok_root_6_9_8_b8
            · exact ok_root_6_9_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
            · exact ok_root_6_9_8_b10
            · exact ok_root_6_9_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix799)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
            · exact ok_root_6_9_8_b12
            · exact ok_root_6_9_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix812)
            · exact ok_root_6_9_8_b14
            · exact ok_root_6_9_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix864)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix818)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix817)
            · exact ok_root_6_9_8_b16
            · exact ok_root_6_9_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
            · exact ok_root_6_9_8_b18
            · exact ok_root_6_9_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix848)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
            · exact ok_root_6_9_8_b20
            · exact ok_root_6_9_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix861)
            · exact ok_root_6_9_8_b22
            · exact ok_root_6_9_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix868)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix866)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix865)
            · exact ok_root_6_9_8_b24
            · exact ok_root_6_9_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix867)
            · exact ok_root_6_9_8_b26
            · exact ok_root_6_9_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1082)
            · exact ok_root_6_9_8_b28
            · exact ok_root_6_9_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1357)
            · exact ok_root_6_9_8_b30
            · exact ok_root_6_9_8_b31

theorem ok_root_6_9_9 : run_root_6_9 T5_9 suffix1437 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_9 ([0, 2289279973488417498, 2314855224510909454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_6_9_10 : run_root_6_9 T5_10 suffix1440 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_6_9_11 : run_root_6_9 T5_11 suffix1440 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix619 = some suffix1440 := by
  have h12 : allH [] run_root_6_9 suffix1440 = some suffix1440 := rfl
  have h11 := prepend (f := run_root_6_9) ok_root_6_9_11 h12
  have h10 := prepend (f := run_root_6_9) ok_root_6_9_10 h11
  have h9 := prepend (f := run_root_6_9) ok_root_6_9_9 h10
  have h8 := prepend (f := run_root_6_9) ok_root_6_9_8 h9
  have h7 := prepend (f := run_root_6_9) ok_root_6_9_7 h8
  have h6 := prepend (f := run_root_6_9) ok_root_6_9_6 h7
  have h5 := prepend (f := run_root_6_9) ok_root_6_9_5 h6
  have h4 := prepend (f := run_root_6_9) ok_root_6_9_4 h5
  have h3 := prepend (f := run_root_6_9) ok_root_6_9_3 h4
  have h2 := prepend (f := run_root_6_9) ok_root_6_9_2 h3
  have h1 := prepend (f := run_root_6_9) ok_root_6_9_1 h2
  have h0 := prepend (f := run_root_6_9) ok_root_6_9_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab03_10
