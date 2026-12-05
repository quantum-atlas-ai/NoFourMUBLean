import MUB6Joint.FirstArithmetic.Parts.Slab10_05.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix388 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_9 ([0, 4060718443769458694, 0, 4501368357505677786, 4529180916447880850, 0, 4409030240150210546, 0, 4608139451288828162, 4608219112945171830, 21, 4293498666298878842, 21, 4526124293034585010, 4607198353561997174, 4346587211082690558, 4607839489411680994, 0, 4508681991027019102, 21, 4139633223856262630, 4049657825123380814, 21, 3986875539379096726, 21, 4409453068075257326, 4247516892457160270, 4094447522202725966, 4013514550046322302, 4229774949493509262, 21, 3959717473324182790, 3914725405975915894, 4355498417592077734, 21, 21, 4301305516683800078, 21, 4139580258320075990, 4031902301473107470, 4553419048987454466, 4527464862658555902, 0, 3870520614723201530, 21, 3834078203764001562, 21, 3681263568020253218, 21, 3978588477290966494] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix438 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([4375053898722844670] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix4 = some suffix439 := by
  have h12 : allH [] run_root_0_8 suffix439 = some suffix439 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

noncomputable def run_root_0_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_9.v).add v.v) T1_10 T2_5 T3_0 T4_9 v

theorem ok_root_0_9_0 : run_root_0_9 T5_0 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_1 : run_root_0_9 T5_1 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_2 : run_root_0_9 T5_2 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_3 : run_root_0_9 T5_3 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_4 : run_root_0_9 T5_4 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_5 : run_root_0_9 T5_5 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_6 : run_root_0_9 T5_6 suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_9_7 : run_root_0_9 T5_7 suffix439 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_0_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.l suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.l ([1660843011968942086] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_0_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.r suffix442 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.r ([0, 2633246782747025822, 3546975544288618474] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_0_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.l suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_0_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.r suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_0_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.l suffix445 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.l ([2470914318765154310] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_0_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.r suffix446 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.r ([3390722001245389282] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_0_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.l suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_0_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.r suffix447 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_0_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.l suffix448 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.l ([0, 1632998525054730246, 699548879973425878, 1226768758944169990, 609855117577593774] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.r suffix453 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.r ([0, 2001748877736621426, 3379252133030271970, 0, 13, 13, 3298961490963841310, 13, 13, 2874866662720247074, 13, 2038172571590918150, 3379595275656790358, 13, 3073253743238161970, 13, 3896787953285423726, 0, 3924003064050620898, 5, 13, 5, 4005454223576156218, 9, 9, 9, 4139617293997636458, 3977741737372388702, 3644467341947649374, 3644646824336444926, 3587653660954522518, 3825010290850655154, 3527878762481576722, 9, 4536272495863719874, 4391458233660496434, 4337607812924411134, 13, 4553939216770885802, 4112884734472465266, 4004763730273929890, 9, 2118983203243919114, 2965359718834318090, 1919263515547338722, 3589377351790542590, 2874078886265941998, 0, 1542056261666897998, 2387, 2649163313137539554, 1884812646996385798, 2387, 1425314514041020438, 2415, 1325338027489632702, 2387, 13, 2621446823898942470, 2411, 2411, 1050926406967861534, 2411, 13, 2658728464623812614, 4094299823968985934, 13, 13, 3526327095860225986, 13, 2667159623070564358, 4048744497388127594, 13, 3823564755920939186, 0, 2387, 3950491222146551294, 3617102438857846366, 3644448740444991086, 2387, 3815809397161012302, 2387, 3563722227367005414, 2387, 3914251104146968214, 3580747902929555302, 3635247863935225574, 2387, 3797614506946071782, 2387, 3563554955570859350, 4427047019803118458, 4301350102738791838, 13, 3968338748291526190, 4526565491818228194, 4103675053279726598, 4004473270225865594, 3833626209994763438, 4093780115011906582, 4265101201531080254, 3985693886760955390, 3959129088573640358, 4472196548790479666, 4085466977515187366, 3995175593743199334, 3833441354602515750, 0, 2757491406311099178, 13, 13, 2675973322170338526, 13, 13, 0, 13, 3414910260624256694, 3235012600494214342, 9, 13, 9, 3243303274649481142, 3423745807216234254, 3225776539612327294, 3388011378666204582, 3018734093465636326, 9, 13, 9, 13, 3716136984475397870, 3653157061515963694, 3626416526411640198, 9, 3491683889106010638, 4193967845800699962, 3643420728602747946, 4264995996307991090, 3545114732529036106] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_0_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.l suffix592 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_0_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.r suffix592 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.r ([0, 2703772485109034078] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_0_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.l suffix594 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.l ([0, 1, 1651101175026593798, 1956711777214689286, 1190951323932028966, 1, 2118911752732143886, 2775637052617756678] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_0_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.r suffix602 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.r ([0, 3308161816306380806, 0, 9, 9, 9, 9, 3843438054193268674, 9, 9, 9, 9, 9, 9, 9, 4275265104198813522, 9, 9, 9, 9, 9, 9, 9, 2686453574949291458, 9, 3398276908850983254, 9, 9, 9, 0, 2137312652809723910, 2995, 1885111571507429382, 2999, 1, 3609830900826632350, 2191584399948345350, 3352976480030848050, 2010982993143877638, 2411, 1632584433954836486, 2415, 5, 3424831120355619622, 5, 3307623489401157042, 2722191643974844422, 4608079187141459982, 2713000280456708102, 4238775392764863602, 4275563922791690246, 1, 4041297808722301790, 2739854138726449158, 4607480649030693470, 2712490141488635910, 4202236070163629658, 1, 4419195024944656718, 2812157876568952838, 4022913673658438866, 0, 2391, 3735043353203927834, 2391, 9, 3762434189307303850, 9, 9, 9, 2419, 3725868890742959018, 2415, 3527789792234802222, 3744208478407006378, 3690077364897565370, 3465020692040260066, 9, 4265989392178882642, 3968914183715883738, 3860819374523083242, 9, 4122282792932280122, 9, 9, 9, 4238694883602950514, 3959744110711491450, 3860586097669548738, 3752688556324506630, 4113046697690617914, 3887954565582785162, 3788893197895027082, 9, 0, 1353679027846729734, 2893170209171638458, 9, 1939462457311145990, 9, 9, 799199729144557758, 2838801291913660938, 13, 2595694872965647226, 1795021453117092294, 2965323744189773882, 1542697011466204322, 9, 13, 13, 9, 13, 13, 3581134973973416258, 13, 2793862625098461190, 3536674490433017738, 3226031677850405178, 0, 9, 9, 9, 9, 9, 9, 9, 3235117612445232106, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 9, 9, 9, 3581508090667035554, 9, 9, 9, 9, 9, 9, 9, 3316595976856138566, 3406570825706535050, 2929233786836702810, 9, 3843254698214629382, 3789184138979362618, 13, 9, 9, 4391088737166028934, 3842589411605653650, 3423553190819665346, 3424014113824344498, 3959881287791014222, 3671905341088610218, 3415103989421257994, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_0_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.l suffix769 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.l ([1893301758290031422] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_0_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.r suffix770 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.r ([0, 9, 9, 2325611141661866266, 9, 2686030688174831594, 9, 9, 3090950309237069546, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.r suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.r suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.r suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.r suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.r suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.r ([3769521156565870354] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_0_9_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.l suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_0_9_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.r suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_0_9_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.l suffix781 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.l ([3126368564592767094] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_0_9_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.r suffix782 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.r ([3396733499468125754] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_0_9_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.l suffix783 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_0_9_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.r suffix783 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.r ([3171803961937450906] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_0_9_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_9.v).add T5_8.v) T1_10 T2_5 T3_0 T4_9 T5_8 suffix440 = some suffix784 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_5 T3_0 T4_9 T5_8 suffix441 = some suffix784
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix448)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
            · exact ok_root_0_9_8_b0
            · exact ok_root_0_9_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
            · exact ok_root_0_9_8_b2
            · exact ok_root_0_9_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix446)
            · exact ok_root_0_9_8_b4
            · exact ok_root_0_9_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
            · exact ok_root_0_9_8_b6
            · exact ok_root_0_9_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix594)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix453)
            · exact ok_root_0_9_8_b8
            · exact ok_root_0_9_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
            · exact ok_root_0_9_8_b10
            · exact ok_root_0_9_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
            · exact ok_root_0_9_8_b12
            · exact ok_root_0_9_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
            · exact ok_root_0_9_8_b14
            · exact ok_root_0_9_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b16
            · exact ok_root_0_9_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b18
            · exact ok_root_0_9_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b20
            · exact ok_root_0_9_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b22
            · exact ok_root_0_9_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b24
            · exact ok_root_0_9_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
            · exact ok_root_0_9_8_b26
            · exact ok_root_0_9_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix783)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix782)
            · exact ok_root_0_9_8_b28
            · exact ok_root_0_9_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix783)
            · exact ok_root_0_9_8_b30
            · exact ok_root_0_9_8_b31

theorem ok_root_0_9_9 : run_root_0_9 T5_9 suffix784 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_9 ([0, 3754448410581892074, 4435362282193208926, 9, 0, 5, 3591174764969667630, 5, 9, 3896342267343278030, 3581718767402724574, 3644865661511003574, 3262165615668079838, 3397326157708922230, 3887493268914801758, 3518501581859548286, 3852312556137279318, 2257847123863809602, 0, 3460737235255945930, 9, 9, 9, 9, 9, 3464924038095817586, 3500979043005049982, 9, 9, 9, 9, 9, 9, 9, 9, 3644751647309654786, 21, 9, 9, 9, 9, 9, 3465213965567839462, 0, 9, 9, 9, 9, 9, 9, 4608843584292259374, 3172111352746338834] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_0_9_10 : run_root_0_9 T5_10 suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_0_9_11 : run_root_0_9 T5_11 suffix837 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix439 = some suffix837 := by
  have h12 : allH [] run_root_0_9 suffix837 = some suffix837 := rfl
  have h11 := prepend (f := run_root_0_9) ok_root_0_9_11 h12
  have h10 := prepend (f := run_root_0_9) ok_root_0_9_10 h11
  have h9 := prepend (f := run_root_0_9) ok_root_0_9_9 h10
  have h8 := prepend (f := run_root_0_9) ok_root_0_9_8 h9
  have h7 := prepend (f := run_root_0_9) ok_root_0_9_7 h8
  have h6 := prepend (f := run_root_0_9) ok_root_0_9_6 h7
  have h5 := prepend (f := run_root_0_9) ok_root_0_9_5 h6
  have h4 := prepend (f := run_root_0_9) ok_root_0_9_4 h5
  have h3 := prepend (f := run_root_0_9) ok_root_0_9_3 h4
  have h2 := prepend (f := run_root_0_9) ok_root_0_9_2 h3
  have h1 := prepend (f := run_root_0_9) ok_root_0_9_1 h2
  have h0 := prepend (f := run_root_0_9) ok_root_0_9_0 h1
  exact h0

theorem ok_root_0_10 : run_root_0 T4_10 suffix837 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 2587030833008085298, 0, 9, 3199968089719869086] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix842 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix842 := by
  have h12 : allH [] run_root_0 suffix842 = some suffix842 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix842 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 3871233270544535558, 0, 2344399516770148358, 0, 1, 3091380879708477186, 2766964162843087702, 3028224983348492290, 3208105463610013170, 3136030114177201978, 0, 3145502793397037578, 9, 9, 0, 3418237347589963678, 17, 0, 0, 3235838359497091938, 3877604847443061650] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix864 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 3719980945224492182, 0, 17, 3886613016697645746, 4111793487448918538, 4436052470999689874, 4264915556629351018, 0, 17, 17, 3850584751998822834, 17, 17, 2918339973649041506, 0, 0, 4192858228736789050, 4030728556562369130, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix885 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2343534275756329538, 2594079804884978018, 17, 4608676399472649514, 0, 4319777097283004826, 21, 0, 4427045675228686762, 4219879998240958938, 0, 0, 9, 0, 9, 4526168718445546146, 3967678470907726354, 4454146214290725370, 3967678505418434946] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix904 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([9, 135106262318848274, 2036920065196837810, 672179853749968214, 0, 0, 2918339545133655730, 17, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix914 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1143719459872974354, 1913482877554222802, 17, 0, 0, 7831032999798906, 0, 6669064981248794, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix924 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1301538241468585574, 0, 0, 0, 21, 637922347050037254, 0, 7620339931681630, 0, 62072777409122310, 2710309354732679186, 0, 0, 53505601730895878] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix938 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([980710632139636742, 7312970840072982, 7225284569564046, 5479389579105554, 0, 0, 7180767409726698, 3128017056532797010, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix947 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2776956257160036358, 5941072918513402, 391821387660527754] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix950 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([21, 6793826167899022, 6547788387575178, 139637976616380418, 203809872831408106, 1162298139103593890] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix956 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([6327782898804586, 1684354033455696394, 0, 2035634924414798130, 0, 2828979994482558458] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix962 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1684353659290586074, 1139418615986482534, 17, 0, 0, 3508882963752452102, 0, 2712646810951295870, 0, 0, 0, 2668746077612306630, 2794732380530102910, 0, 2658419309786145582, 4260412943315772422, 2136116712105387014, 0, 2460736610988880638, 3162796861312472346, 2172594723913471186, 5, 17, 17, 17, 3188574150478273274, 0, 3491044006250018474, 3563383443477764826, 0, 2118278702377736858, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_5.v) T1_10 T2_5 L3 L4 L5 suffix0 = some suffix994 := by
  have h12 : allH [] run_root suffix994 = some suffix994 := rfl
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


end MUB6Joint.Seed0Native.Slab10_05
