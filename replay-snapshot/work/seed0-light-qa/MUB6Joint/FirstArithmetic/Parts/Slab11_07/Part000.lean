import MUB6Joint.FirstArithmetic.Parts.Slab11_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_7.v).add v.v) T1_11 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([140410721432023038, 6054403544886846, 2145747150399705086, 1, 0, 2919520612988719102, 1, 2965558787972673038, 1, 1, 3555240728908632062, 3425462511520288558, 1, 3736386806416019198, 3362649610997575022, 0, 1, 0, 3526791041453567998, 0, 2992298911078813254, 2938774684896201910, 13, 3582842207639432638, 3227471253843364974, 3425629636860808358, 3209483243487341590, 3173472038587558762, 13, 13, 0, 13, 0, 4150155021895814998, 0, 1797998516990804714, 0, 17, 17, 1184951515272594714, 17, 17, 1648325175702801950, 1270022631102967646] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix44 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2215777590309105254, 3260611853119811534, 2875196524883889638, 2955149307984195582, 13, 2756209846862162090, 0, 0, 0, 3125505203415546218, 3216272094815288010, 3634411626543839594, 3913696495021972170] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix57 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2894222474494563578, 3645778254254806306, 2874112148919808778, 4490762847701169350, 2090297286243382278, 3062455357511711330, 2892483821858577026, 3323663072277416634, 4102786038529358018, 3626213846906558834] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix67 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4598243372093971130, 0, 4491463132131456634, 2821672299557770706, 4562960607929693786, 3949899837041800890, 3095470273860727902, 4609083449036588686, 3967677963951274466, 3625404521836735058, 3869083046220634322, 3189905986369493298] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix79 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3635929243317938570, 0, 2839282077796890154, 4059204550513390874, 3243596541285364318, 0, 3806525069437647106, 4345980710087121482, 3862163759971692934] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix88 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2938968200110092894, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix92 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 1741515889153015814, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_7.v).add T3_7.v).add v.v) T1_11 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix97 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix99 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 3197562987983103450, 3463275297462895882, 17, 3535332453296850514, 0, 3751505622251021338, 3760512383301805442, 21, 17, 3449763974661809922, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 3413735693131015586, 17, 3440756930042644098, 3679447684632413642, 17, 3440756973134734986, 3386714249893463298, 17, 3386713949170370034, 3589375898176439586, 17, 17, 3413735521324017138, 0, 17, 0, 3949662949125932690, 21, 13, 3760511696308356930, 0, 17, 17, 17, 17, 0, 17, 3778526412561491594, 17, 3526324936549836570, 13, 13, 13, 13, 3499303536085894834, 3679447478381962722, 17, 17, 17, 3490296337023952522, 13, 4012713060558800546, 13, 13, 3760511593145444154, 4409268605191950342, 0, 17, 21, 0, 17, 0, 17, 3472282101664597474, 17, 3769518989876496002, 0, 4454066391009273594, 4607249552458802850, 4228885602686944586, 0, 3940656085146723770, 3769519325126706778, 4138813833138021986, 4165835723026998658, 3967677055954929394, 4102785233842529794, 21, 3733490682684728738, 4138813979133470090, 21, 13, 3985691566100104762, 4210871633548190954, 4608287341069198650, 0, 21, 4093778025851446562, 21, 0, 0, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_7.v).add T4_9.v).add v.v) T1_11 T2_7 T3_7 T4_9 v

theorem ok_root_7_9_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.l T4_9.l T5_0.l suffix221 = some suffix394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.l T4_9.l T5_0.l ([0, 4607506866085368302, 21, 4095956846725195074, 21, 0, 4012714434277773846, 4246901658093834446, 4607858559515971854, 4608113543603773526, 17, 17, 3904628768700826334, 4336974427786469590, 17, 4183850773483279022, 4607769919675167590, 21, 17, 17, 3877606470546969874, 4246901631745119078, 17, 17, 4445060886791598350, 4553393491537608710, 17, 17, 4363995470443811670, 4607268989758067174, 0, 1, 21, 1, 3733491421310386702, 21, 4418382191682404358, 21, 21, 21, 21, 21, 3688454995364033414, 21, 4607224846771650990, 21, 1, 21, 1, 21, 21, 21, 21, 0, 4456350559009678038, 4609543212575334798, 9, 13, 4230450148609483670, 4608919549223788934, 13, 13, 4186001853993534850, 4609384173913113558, 3889811056605447746, 4050217081405752978, 4608725008236348530, 3245523905885661330, 3700598677561444186, 13, 13, 13, 4275485040884499706, 4608812960568476502, 3889538755678832130, 0, 21, 21, 21, 4609130381219807406, 21, 13, 13, 21, 21, 21, 21, 4608935960541709126, 21, 4331388683099567514, 21, 13, 21, 21, 21, 21, 21, 21, 0, 17, 4607795663407478138, 4607997922514515074, 17, 17, 17, 4300944113965503850, 17, 4490094541998634810, 17, 17, 4607285963150414822, 17, 0, 21, 21, 21, 21, 17, 21, 4607232860837164014, 21, 21, 21, 21, 21, 17, 21, 4607381646759056890, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 3843147387986954402, 4608680065313351426, 3583302089916098762, 4311608851170457858, 4608785893332723058, 0, 21, 21, 21, 21, 4608864715259930010, 21, 4078891545793144754, 21, 21, 21, 21, 4608907887952930730, 21, 3925610193133512978, 21, 21, 21, 21, 21, 21, 21, 21, 3751506535787545666, 21, 4184943475267126586, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix394
  | decide +kernel

theorem ok_root_7_9_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.l T4_9.l T5_0.r suffix394 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.l T4_9.l T5_0.r ([0, 4607480011314520710, 4608953424766907450, 21, 21, 4607479160609424666, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_7_9_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.l T4_9.r T5_0.l suffix405 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.l T4_9.r T5_0.l ([0, 3434411624055794066, 4493021668385527882, 4060516636318321218] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_7_9_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.l T4_9.r T5_0.r suffix409 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.l T4_9.r T5_0.r ([0, 4420910667591063242, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_7_9_0_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.l suffix414 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.l ([0, 17, 17, 2909333174388106626, 3251606840834098182, 17, 17, 17, 17, 17, 17, 17, 3242599018524313018, 17, 17, 17, 17, 17, 17, 13, 3760513667077579390, 17, 17, 13, 17, 17, 17, 17, 3688455535917433922, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_7_9_0_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.r suffix447 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.r ([0, 17, 3386714404927521510, 3616398565546435166, 4012715556365607046, 17, 17, 2810254198201771218, 3143520785610081118, 17, 17, 2691, 3895621179744191198, 17, 17, 17, 3089476932658562306, 17, 21, 4084772986536919262, 21, 17, 17, 3314657347512697710, 3607391512483963390, 17, 21, 3976685981040075494, 21, 17, 17, 17, 3499304558547706798] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_7_9_0_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.l suffix480 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.l ([0, 13, 3387925176201094322, 13, 13, 13, 13, 13, 13, 3458826082409974082, 2691, 2731964568834370202, 3272678273972754794, 1837477192546659202, 2386916519336913314, 1641759972382031318, 2137367012316290062, 13, 13, 13, 13, 13, 13, 13, 13, 4238309191244817890, 4607824151965869006, 13, 13, 2999405878599632978, 3508312782915176026, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_7_9_0_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.r suffix513 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.r ([0, 3770933455060906734, 4068382137026646390, 13, 13, 2730307272701384138, 3081821140293932130, 13, 5, 2691, 4608356188299235958, 3736724992247732114, 3772665519816054314, 2691, 3490896640456521002, 2569782464885037490, 2831034957827151914, 13, 13, 13, 13, 13, 13, 13, 13, 4608210923035624094, 21, 4412036323398464786, 4610291413048062870, 4012856799363753010, 4346448627624743526, 13, 3664113339765626354] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_7_9_0_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.l suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_7_9_0_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.r suffix547 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.r ([2945361778459969466] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_7_9_0_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.l suffix548 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.l ([2495002901619067634] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_7_9_0_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.r suffix549 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.r ([3431751624505440746] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_7_9_0_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.l suffix550 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_7_9_0_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.r suffix578 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.r ([0, 17, 17, 2695, 3904627682921096354, 17, 17, 17, 3107490746813843034, 17, 17, 17, 4012713360728651314, 17, 17, 17, 17, 17, 17, 3976685422434636930, 21, 17, 17, 17, 3481289653014340866, 17, 17, 17, 4336972825638458554, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_7_9_0_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.l suffix611 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.l ([0, 3423156460395297666, 2691, 2785857453392989034, 3209371740225874626, 17, 2691, 1857826273264815894, 2299416711646576382, 3369596079320734838, 4139482599354932162, 3200258274890877834, 17, 17, 2146038168172916438, 2515500343125241574, 3896403951665371226, 4607823185112376962, 3546957045865154730, 17, 3535333461070579882, 2731366108091968386, 3163852538656459466, 4319943733424683202, 17, 17, 3109826097796058018] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_7_9_0_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.r suffix638 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.r ([0, 2691, 2695, 3808614442175715762, 4610585201209341954, 2691, 2695, 2867116512852843790, 3146365756690668082, 2695, 2695, 3664313617024232178, 4304062164132686346, 2695, 2695, 3065194481282264774, 3898756219350924902, 4608174866353816842, 21, 4060543402554869626, 21, 4264917325806373514, 2815, 3808087419623528858, 4384794608912045994, 4608288347569203018, 21, 3844290734049937666, 21, 3913740849148071362, 2695, 3573855146139568898, 4240625402681289218] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_7_9_0_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.l suffix671 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_7_9_0_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.r suffix672 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_7_9_0_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.l suffix705 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.l ([0, 17, 17, 844111849683357694, 1042446327164190718, 17, 294576042382262270, 17, 1434267298362167294, 17, 17, 1721927391985905598, 2181479443989135062, 17, 17, 978613664460824574, 17, 17, 2334732505440685958, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_7_9_0_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.r suffix726 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.l T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.r ([0, 1747404496882306034, 2242800696842525298, 1560597710472486462, 2092180495864437666, 17, 17, 637078372853227286, 1326357530867145886, 17, 2815, 1740714366154350590, 2182339860327571318, 17, 17, 1042612771088244718, 3084973936812838238, 3819060767060253542, 2713220748276669590, 3001723297197988322, 17, 17, 1514902514288303598, 2055694680158378834, 17, 2815, 2893381255272710022, 3537721500746391038, 17, 17, 1559937668203913214, 1983557568601005814] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_7_9_0_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.l ([3206570723680675442] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_7_9_0_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.l T5_0.l.r ([3544340653043598682] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_7_9_0_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.l suffix760 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.l ([3787782369908164466] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_7_9_0_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.r suffix761 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.l T4_9.l.r T5_0.l.r ([4490370300580636034] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_7_9_0_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.l suffix762 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_7_9_0_b4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.r suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.l T5_0.l.r ([3161534603305518802] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_7_9_0_b4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.l suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.l ([3170542682105284866] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_7_9_0_b4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.r suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.l T3_7.r.r T4_9.l.r T5_0.l.r ([3814557480710526938] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_7_9_0_b4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.l suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.l ([3305649498619537362] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_7_9_0_b4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.r suffix767 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.l T5_0.l.r ([3607390545089365722] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_7_9_0_b4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.l suffix768 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.l ([4156874652807146034] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_7_9_0_b4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.r suffix769 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.l T4_9.l.r T5_0.l.r ([4607489316482746458] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_7_9_0_b4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.l suffix770 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_7_9_0_b4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.r suffix771 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.l T5_0.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_7_9_0_b4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.l suffix804 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.l ([3278628505757190842] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_7_9_0_b4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.r suffix805 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_11.l.r T2_7.l.r T3_7.r.r T4_9.l.r T5_0.l.r ([0, 3544340841527199386, 3985693777109771498, 3888387683110230314, 4293993125078144810, 17, 17, 2712517172995201842, 3055151230281062762, 17, 4485592951897582418, 3609330382003555058, 4330100003932346826, 17, 17, 2928342344946884606, 3442258289532869950, 4111794497244333250, 4517118627192922886, 13, 13, 17, 17, 13, 13, 17, 4607189962149479642, 3951551177125963906, 4537151207517972266, 17, 17, 3806697791545698986, 4608453218057050442] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_7_9_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.r T4_9.l T5_0.l suffix413 = some suffix838 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.l T2_7.l T3_7.r T4_9.l T5_0.l suffix414 = some suffix838
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix758)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
            · exact ok_root_7_9_0_b4_b0
            · exact ok_root_7_9_0_b4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
            · exact ok_root_7_9_0_b4_b2
            · exact ok_root_7_9_0_b4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
            · exact ok_root_7_9_0_b4_b4
            · exact ok_root_7_9_0_b4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_7_9_0_b4_b6
            · exact ok_root_7_9_0_b4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix671)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix611)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix578)
            · exact ok_root_7_9_0_b4_b8
            · exact ok_root_7_9_0_b4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix638)
            · exact ok_root_7_9_0_b4_b10
            · exact ok_root_7_9_0_b4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix705)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix672)
            · exact ok_root_7_9_0_b4_b12
            · exact ok_root_7_9_0_b4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix726)
            · exact ok_root_7_9_0_b4_b14
            · exact ok_root_7_9_0_b4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix766)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix760)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix759)
            · exact ok_root_7_9_0_b4_b16
            · exact ok_root_7_9_0_b4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
            · exact ok_root_7_9_0_b4_b18
            · exact ok_root_7_9_0_b4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix764)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix763)
            · exact ok_root_7_9_0_b4_b20
            · exact ok_root_7_9_0_b4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix765)
            · exact ok_root_7_9_0_b4_b22
            · exact ok_root_7_9_0_b4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
            · exact ok_root_7_9_0_b4_b24
            · exact ok_root_7_9_0_b4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_7_9_0_b4_b26
            · exact ok_root_7_9_0_b4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix804)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix771)
            · exact ok_root_7_9_0_b4_b28
            · exact ok_root_7_9_0_b4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix805)
            · exact ok_root_7_9_0_b4_b30
            · exact ok_root_7_9_0_b4_b31

theorem ok_root_7_9_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.r T4_9.l T5_0.r suffix838 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.r T4_9.l T5_0.r ([0, 4048743532647302426, 4607374467211158470, 4608245782078985786, 4608786248155338098, 3490297264844859098, 3905455670983399514, 0, 3499303734006809674, 21, 4192858213926241078, 21, 17, 17, 3386714069919802666, 3661433853532079078, 17, 21, 4282929458864604386, 21, 17, 17, 3458771019482375802, 3706469179556472138, 21, 21, 21, 21, 17, 21, 3733491361188824030, 21, 21, 21, 21, 21, 17, 17, 3778526790300722474, 21, 4607241847022765434, 0, 2695, 21, 4502388791100577354, 21, 4607366508606346466, 4535968570093343606, 3290489612463511666, 5, 2695, 21, 21, 21, 2695, 4607989669270910490, 3952764283003083522, 3889634844233177306, 21, 21, 21, 21, 4607858779731780422, 21, 4222699915442132522, 21, 21, 21, 21, 21, 2695, 21, 4610096554559723594, 21, 4608679947430205218, 0, 17, 17, 17, 2972383256833115538, 17, 17, 17, 17, 17, 3008411452347377346, 17, 17, 17, 17, 17, 17, 3125505506238743906, 3359692858819830866, 17, 17, 17, 17, 17, 17, 17, 3368699533904381306, 17, 17, 17, 17, 4102786109868123890, 0, 2819428867347847282, 3090392272101971642, 2434550691625179626, 1567630472824003250, 3364621977917595406, 3697462779926567146, 3081937945444228746, 2822000498725362258, 1522224194468306230, 2054062551620180786, 1659799305344523558, 3832571691377833282, 4346158314707489558, 3155003765480757306, 5, 2630110651561293794, 3017772209381840474, 5, 2815, 4544139629272315258, 3600965178541218458, 3601061875921459370, 2639116918414617050, 3125506017883338834, 2425226755544456178, 2668596971568110106, 4608271230104033466, 3994700581697438718, 4608096600333235298, 3571362152408999402, 4607366877260453482, 3994700001659069882, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 17, 21, 3449764747864835146, 21, 17, 17, 17, 17, 17, 17, 17, 21, 17, 17, 17, 17, 21, 21, 21, 21, 17, 21, 17, 21, 21, 21, 21, 21, 17, 17, 17, 21, 4048743154640029170, 0, 4508111626277528286, 21, 4141134191741900242, 21, 3440758472186111362, 3922644044970668958, 3172587490598983650, 5, 4607897944770771038, 21, 4609578259498530794, 21, 4116297663929113626, 3895621562070590890, 3483309175398734362, 3492597635284473946, 21, 21, 21, 21, 3994701191515243446, 21, 13, 13, 21, 21, 21, 21, 4003707771959641434, 21, 4608927941555222354, 21, 4608130801535104818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_9_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.r T4_9.r T5_0.l suffix1071 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_7.r T4_9.r T5_0.l ([0, 3334902231148469270, 3663769870916393450, 2595845717574556934, 3073499201687001802, 3190847426018880686, 4186274842112384222, 3583566462331305134, 2739951636163551230, 3361702909652770206, 13, 13, 13, 13, 4014900776509905498, 3334224347871177950, 4311479319248534806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_7_9_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.r T4_9.r T5_0.r suffix1088 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_7.r T4_9.r T5_0.r ([0, 3789966907063408778, 4366515104250862226, 4312524419676248306, 3754597395220929330, 3618636263529126714, 5, 4609551660707322138, 21, 4221846372279655034, 4150069815752530178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_7_9_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.l T4_9.l T5_0.l suffix1099 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.l T4_9.l T5_0.l ([0, 4607434268848597170, 9, 4608951662258973362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_7_9_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_7.l T4_9.l T5_0.r suffix1103 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_7.l T4_9.l T5_0.r ([0, 4607803649423869770, 21, 21, 21, 4590408275726182690, 21, 4591507786422340234, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_7_9_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.l T4_9.r T5_0.l suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.l T4_9.r T5_0.l ([3942560900042026030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_7_9_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_7.l T4_9.r T5_0.r suffix1117 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_7.l T4_9.r T5_0.r ([0, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_7_9_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.r T4_9.l T5_0.l suffix1121 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_7.r T4_9.l T5_0.l ([0, 17, 0, 17, 17, 17, 4255906902752991170, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4580166440660424250, 17, 17, 17, 17, 17, 17, 17, 3896332646617714254, 0, 4608317565921917914, 4608555232911157722, 3601201022525189050, 4096772654288030522, 3895618493046448102, 4607274963654827526, 3128199959298363062, 3718435092626378398, 4392733675858705202, 3979652130236951538, 3869849926610664750, 3655366388398362278, 4608511831520409922, 4608678983619291114, 4123653952650742114, 4607337493031500806, 4607830143714523586, 3461308405776526290, 3943378103469697874, 4608942123053791650, 4608295326858091466, 3790325470703438854, 17, 17, 3035433142017363790, 0, 17, 2711172510055395158, 2443565079402213374, 17, 17, 17, 3616396481154288634, 2911587956648922950, 3501823193056030526, 17, 17, 2163867540769456126, 17, 17, 3407396262585102094, 17, 4607248515908926426, 4608836174891994678, 17, 4148761262930866174, 17, 3850584306215528522, 9, 4607971937160039122, 17, 17, 3571361858099555550, 0, 17, 4336972824681920818, 3415885836676344794, 3906954014840580938, 17, 17, 2838853716283264958, 3465082711365988294, 17, 3672968422802820110, 17, 3262868203597950830, 17, 4607461841670567674, 4096008674095417602, 17, 17, 3473896551194143682, 3996472429053143834, 17, 17, 3654593822566042630, 17, 4607768536048750254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_7_9_0_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.l T5_0.r.l suffix1228 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.l T5_0.r.l ([0, 17, 21, 4508108568044902010, 21, 17, 17, 3616396267463137234, 3841576412233115306, 13, 13, 13, 21, 17, 13, 17, 4120798631084464170, 21, 21, 21, 21, 17, 17, 3931648515955095154, 21, 21, 21, 21, 21, 17, 17, 17, 4445058104584189626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_7_9_0_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.l T5_0.r.r suffix1261 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.l T5_0.r.r ([4607434501866497810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_7_9_0_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.r T5_0.r.l suffix1262 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.r T5_0.r.l ([0, 4608705007492614218, 21, 21, 21, 2695, 4608199581183474686, 4565472200392171078, 4610473395308854154, 4608932863766714882, 21, 4475214897187351442, 21, 4167175463274179554, 4590478644159810218, 4250078638593904262, 4610481001294351670, 21, 21, 21, 21, 2695, 21, 4592142611566185082, 21, 21, 21, 21, 21, 4608511029250415122, 21, 4258884275025284002, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_7_9_0_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.r T5_0.r.r suffix1295 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.l T4_9.l.r T5_0.r.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608581519339063530, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_7_9_0_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.l T5_0.r.l suffix1328 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.l T5_0.r.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3458770933557929626, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_7_9_0_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.l T5_0.r.r suffix1360 = some suffix1361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.l T5_0.r.r ([4273922079555774498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1361
  | decide +kernel

theorem ok_root_7_9_0_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.r T5_0.r.l suffix1361 = some suffix1392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.r T5_0.r.l ([0, 4607329725220010726, 4030727356419304478, 2957283205851701246, 3245592996409777478, 17, 2179748649201426094, 1668920045994262526, 2083400865745477094, 3396510171875970750, 3887420123780468102, 3110413379611037694, 3646640587816050686, 2468558093405614078, 2290732491579400190, 4607255031506582282, 4607426083403073626, 4384924423946591990, 4412051824798866362, 4282930192740272846, 3260612782211746514, 2605528176289513470, 2893960957506100430, 4499469867387338062, 4607926072760642298, 3979643342733053702, 4610454990762286670, 17, 3652424226979294822, 2731812575293730814, 3200529859760127998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1392
  | decide +kernel

theorem ok_root_7_9_0_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.r T5_0.r.r suffix1392 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_11.l.l T2_7.r.l T3_7.r.r T4_9.l.r T5_0.r.r ([0, 4607346954220124546, 4463848136808339194, 3299583733551602394, 2675646389249145858, 5, 5, 4607828981802708030, 4608102545683933578, 4106205851193188038, 3862779204290485138, 3053788516787732478, 3472923083944238374, 2588154982742105830, 5, 4607857470177805946, 21, 4150790571151071554, 5, 3850584720413210882, 3968276805785229042, 3011133858943867554, 4608199250220697834, 21, 4610455455272614874, 21, 4327964360553311422, 4607566469814303218, 3475425647029919238, 3407784198872767314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_07
