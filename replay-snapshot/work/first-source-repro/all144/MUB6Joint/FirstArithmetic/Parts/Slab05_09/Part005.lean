import MUB6Joint.FirstArithmetic.Parts.Slab05_09.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix4123 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix4123 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix4124 = some suffix4310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_8 ([0, 4007691477547933702, 4610980373597163998, 3210211519700688902, 0, 21, 3862499611097559046, 21, 21, 1, 21, 21, 21, 4087731586938413062, 4609736036452671710, 21, 3953369227550269446, 0, 3790912531120492550, 4611084837007806974, 4610742193047573546, 3917205692013060102, 4610672443114393678, 21, 3818979000463110150, 3710233494887076710, 4610315022367622970, 3972040070016057350, 0, 21, 21, 4609154814657127302, 4608504066948539890, 21, 4610253239971972442, 4609840111312086826, 4609866628600382174, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608987277977281246, 1391, 21, 21, 21, 21, 21, 21, 4607971276688094746, 4607654891969713994, 21, 21, 21, 21, 21, 21, 1379, 1379, 21, 21, 21, 21, 21, 21, 9, 4608270342848289106, 4610050104624744666, 4609619431023528522, 4609557755302369202, 0, 9, 9, 9, 9, 21, 21, 4339253430756952634, 4519247881888672690, 4608589970615417314, 4608260374430866322, 21, 21, 21, 21, 9, 9, 9, 4365149128682142506, 4608528664960501930, 4609259110232859866, 3120743859419513598, 0, 4610828456963884594, 4610437520374671362, 0, 21, 4610437323821474790, 4610068137216188742, 4609997965964796398, 21, 4331754763366298802, 4484692433016594886, 4610942781992477190, 4610199675316167262, 4168846721819854410, 4240930704036030194, 4456786826986103954, 4564811645257524554, 21, 13, 3871767476431676858, 3871820252939298410, 13, 0, 4610411158771360946, 4610358665538139554, 1399, 1399, 21, 21, 21, 21, 4530133049312408882, 4476063808967677490, 4610978215405114086, 4610960992455734282, 21, 21, 4610129486918427398, 4610041757844870094, 4376065080984995794, 4610278649668897002, 1379, 1379, 21, 21, 4609311329258480994, 4609153197043385914, 3845040547548121162, 3971273278400411962, 3925942613212407626, 1399, 13, 21, 4258654832088049146, 4429738841336202914, 4609425858814182786, 3417532834852242890, 3872378805080020906, 4060531633031751378, 4141684385577372362, 3673345208955332738, 0, 3817372436184304154, 3898428433148939066, 3943015828779813346, 4050943889793166218, 13, 21, 4230947138372659210, 4347856010588178674, 13, 3484519480356883202, 3425700006435310050, 3434716001581599522, 13, 13, 3853102166686329098, 3510978127455464574, 3501601492344622010, 3501469550609607998, 13, 3861502434877352642, 13, 3092240119435226246, 13, 4077771974467086602, 3110412848331754170, 3780859855030798210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4310
  | decide +kernel

theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix4310 = some suffix4481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_9 ([0, 4610562731211314466, 0, 4411745762740858886, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608724897970583082, 21, 4608373221803292754, 21, 0, 3682469975496331950, 5, 4303755093586482218, 3961068260044052146, 21, 21, 3466410623535945242, 5, 4609664206157441530, 0, 21, 4607928051687696402, 4607417998542997986, 21, 4609470967433242826, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 1391, 4608372444264621658, 21, 21, 21, 21, 21, 4607356108023060626, 21, 21, 21, 21, 21, 21, 1391, 4607989220645243418, 21, 21, 21, 21, 4608112684072258042, 21, 21, 21, 9, 9, 9, 21, 21, 4609223933229632394, 4194735068694526766, 4607786437757529326, 21, 4608005563671562818, 21, 4517116655123320126, 4607794655359658410, 21, 0, 4610094945134000530, 4609813912513280738, 0, 4610271026570737314, 21, 1391, 4609045435401824622, 21, 21, 21, 21, 4115451001559848786, 5, 4241332202509440466, 3952798850497910570, 21, 21, 4609936470915626154, 4609813621839951250, 4610182227443067410, 4610050672384760602, 1391, 1391, 21, 21, 4608977506968397610, 21, 4214634783885916778, 4277641541616409450, 1407, 4493458253635656642, 21, 21, 4609794942734411634, 4609654531512309866, 4460496449527880798, 21, 4608942460144002962, 4608538187681499466, 4033968204844898786, 3745149362095790762, 4609662932971509882, 4609285319295343122, 4591815649639566494, 0, 4069538830399368358, 4375739624171523718, 4302907973889936846, 4482761979469238270, 21, 21, 4554784098742610450, 4608607615090715418, 3583677836794645542, 3772903787682864526, 3520293190300814542, 3745473171257904910, 3880414035402385946, 4051533228938742506, 3970107795950152178, 4177159029448698634, 3573984541475679686, 3564335226986385206, 3483103711460118526, 3843866268300266354, 3960863101404015710, 3951389709269978066, 4113281801092042006, 3083206531607744006, 3155211348705726430, 3546690265804991330, 3654662307476343910, 4608520168914169478, 4446530582136269506, 4608172260344253494, 3465977316425346238, 4150172615845806006, 3699636731912268466, 4086594456094518334, 4598866767463587838, 4239233058586102514, 4535340336273608414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4481
  | decide +kernel

theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix4481 = some suffix4482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4482
  | decide +kernel

theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix4482 = some suffix4482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4482
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix4123 = some suffix4482 := by
  have h12 : allH [] run_root_2_11 suffix4482 = some suffix4482 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix2415 = some suffix4482 := by
  have h12 : allH [] run_root_2 suffix4482 = some suffix4482 := rfl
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

theorem ok_root_3 : run_root T3_3 suffix4482 = some suffix4487 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3209459306583699462, 4249990680328044846, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4487
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix4487 = some suffix4489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([5, 3055535642449539750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4489
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix4489 = some suffix4489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4489
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix4489 = some suffix4489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4489
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4489 = some suffix4607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3814556923086931042, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 9, 1, 3162893419398463494, 1900526605296617642, 0, 2515754916974415878, 1750805149073814390, 4575653069930176882, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2993355233321988102, 2560605457361432582, 1, 1, 2912502108524785670, 2425753027453353990, 1, 1, 0, 881935877288898982, 171097641507262814, 1669392910442083482, 2075416165256344690, 1125086276307211174, 0, 1, 3154554001508130822, 3317737216368414726, 2758754774197686278, 3092398854879924230, 1903799992988144866, 0, 2254132911721844742, 773211924232287290, 0, 9, 9, 1, 9, 1516026573372325894, 9, 1, 9, 9, 9, 1, 9, 1821919092080009222, 9, 9, 9, 9, 9, 9, 0, 9, 7922269014336602, 9, 448962139859657970, 9, 1133772745103459490, 9, 2533751921427652614, 1161150447196226414, 0, 2956017566695112710, 9, 2127670581501767686, 9, 1, 2587547319997014030, 9, 3306642693931864070, 2532333926269776566, 9, 0, 943970323453384274, 9, 13, 9, 3028873557760844006, 203759300129172226, 0, 0, 7921534122133506, 7012430784334154, 9, 9, 2704473156620011274, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4607
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_9.v).add T3_8.v).add v.v) T1_5 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix4607 = some suffix4607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4607
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix4607 = some suffix4609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 4607797860174501050] ++ tail) = some tail from by
      intro tail
      rfl) suffix4609
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix4609 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 3388583818521960454, 0, 1, 1, 1, 1, 1, 1, 3317097970404294662, 3599839807848882182, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3509951962024755206, 3717021255743258630, 1, 3573152087706017798, 3735466246341468166, 4158383356215377926, 0, 1, 1, 1, 1, 3870284586443636742, 1, 3690421852928671750, 4059611967111913478, 3852798090354622470, 4032572477008723974, 3888782426563993606, 4257946272676896774, 4105210681435619334, 4609774214958035922, 4609033753363943646, 4204360010791247878, 0, 3671958992153493510, 0, 1, 1, 1, 1, 1, 1, 9, 1, 5, 2766717944746909702, 3371062431295852550, 3280893101922099206, 3217552888100761606, 5, 4031363281353441286, 0, 3509750051501383686, 3280259765668110342, 3180723370704920582, 3608934950954475526, 3334452696548835334, 3189897962023018502, 1, 9, 3753208451574882310, 3833886449063231494, 3501288102781902854, 3433382492795101190, 3482473130976026630, 17, 3788652411345043462, 3518678051517374470, 3459335545554370566, 3644840005998166022, 3671153733559246854, 3959969448431001606, 4130398458473185286, 3726089766175932422, 3743422747286331398, 3206571146235224350, 4589968462609358942, 0, 3753199912978530310, 3415720109050478598, 3199143145398165510, 3528618435109240838, 5, 3654648323800121350, 3564312870064345094, 5, 5, 3932912975222013958, 4049228558455660550, 0, 3906383786658562054, 3834080082647793670, 3807374929299570694, 3662987294578491398, 3897561451293696006, 3780564626637144070, 3600209819096170502, 3969574867373596678, 3924336724378714118, 3897605174195044358, 3789316679433732102, 3969750935170433030, 3906542417089175558, 3879793274694336518, 3744536010283220998, 4041236619928641542, 3995826996119912454, 3969222929080041478, 3851716163250012166, 4032431885306208262, 3960057872697573382, 3942439014654763014, 3779957876750090246, 4113461279587540998, 4086131990601023494, 4059488341167718406, 3978098298901929990, 4104647748872077318, 4059356880883818502, 4041702838502473734, 3924336818725437446, 3473040356514144262, 4113268418342109190, 3726328208969089030, 3189898734453826038, 4149305633966596102, 4355798754307325958, 0, 1, 4005568574710792198, 1, 3888589282194595846, 1, 5, 1, 3861823011553558534, 5, 5, 1, 3978837093539848198, 5, 5, 5, 5, 4167653939986137094, 4167399008116916230, 4131721771191754758, 4077414856358084614, 4167838821030699014, 4149622301578190854, 4122925875603578886, 4041667783289372678, 4230634026389282822, 4194921600822239238, 4167706631005323270, 4231021097121464326, 4230862939455258630, 4195132917382078470, 4149956372858355718, 3887806757247016966, 4392737903115247622, 4221214252918886798, 4104955938804563974, 3753288492751663550, 0, 2567060402673796130, 3134716403928789926, 2559535104254809834, 4508894513100603398, 0, 1, 3681388198267772934, 3969539001007480838, 4086052273234690054, 3725109239866806798, 4608646682874319558, 0, 5, 5, 5, 5, 4204008055820664838, 4419706296513703942, 5, 5, 4537679640818716678, 5, 5, 5, 0, 3171953623869429178, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_8.v).add T4_3.v).add v.v) T1_5 T2_9 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix4812 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_8_3_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_7.l suffix4813 = some suffix4813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4813
  | decide +kernel

theorem ok_root_8_3_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_7.r suffix4813 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_7.r ([0, 1, 1, 1, 1, 2894809256633884678, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1265050198505136134, 1, 1, 1, 972774997331747822, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 945754137768416874, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_8_3_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_7.l suffix4858 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_8_3_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_7.r suffix4858 = some suffix4860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_7.r ([0, 441348759934092270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4860
  | decide +kernel

theorem ok_root_8_3_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_7.l suffix4860 = some suffix4860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4860
  | decide +kernel

theorem ok_root_8_3_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_7.r suffix4860 = some suffix4861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4861
  | decide +kernel

theorem ok_root_8_3_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_7.l suffix4861 = some suffix4861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4861
  | decide +kernel

theorem ok_root_8_3_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_7.r suffix4861 = some suffix4861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4861
  | decide +kernel

theorem ok_root_8_3_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_7.l suffix4861 = some suffix4861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4861
  | decide +kernel

theorem ok_root_8_3_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_7.r suffix4861 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_7.r ([2759187135170150406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_7.l suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_7.r suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_7.l suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_7.r suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_7.l suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_7.r suffix4862 = some suffix4862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4862
  | decide +kernel

theorem ok_root_8_3_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.l T4_3.l T5_7.l suffix4862 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.l T4_3.l T5_7.l ([2912467532973199366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_3_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.l T4_3.l T5_7.r suffix4863 = some suffix5113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.l T4_3.l T5_7.r ([0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3264024539351756806, 0, 1, 1, 3056615943367644126, 2155465010497418150, 1, 1339, 2940846207417946894, 1238441526647984878, 1, 1, 1, 2741249621307339534, 1, 1, 1, 2391407011597607406, 4185868273847111686, 3735007200783585286, 3110043412242044402, 2551157254577255954, 4096262937716813830, 1347, 3083663928790226378, 1347, 1, 1, 2866734683934561674, 1, 1, 3336006245679306018, 2714263207311193442, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3300581710927040518, 0, 1, 1339, 2418429994765206858, 1339, 1, 1, 1044833148645324738, 1, 1, 1959062902716876018, 1, 3997694408558256134, 1347, 3012771816259671458, 1347, 3890167110166765574, 1351, 2562544950162482882, 1351, 1, 1351, 3436110181705868442, 2427259885833536842, 1, 1351, 2008602416536036470, 1, 3002644114046623750, 1, 2976146420326793222, 3663759576541663238, 0, 1, 1, 4058888845959589894, 1, 1, 1, 3987139398418509830, 1, 1, 1, 1, 4175991764554076166, 4599645886438297606, 4373977894217437190, 21, 4455398731759071238, 3529459002633089606, 0, 4095505593517732422, 3734716452796625486, 13, 4303040817972375878, 3861134098961527094, 3110104984431867730, 2551254011063597010, 13, 4609593155392417910, 4311871898653650950, 2830767459122140970, 3987533508292637702, 3635769098865996850, 13, 13, 3727047843223072774, 0, 1, 3915328764789800966, 4176941613231112198, 1351, 1, 3888536062861426694, 4132196179832987654, 1351, 1, 1, 1, 4032756065504018438, 1, 1, 1, 3988037046188253190, 4257610788504678406, 4131202256260345862, 4536930069301030918, 4284280061738708998, 4239825285780766726, 4104435951159050246, 4483221442807590918, 4212609830482128902, 4203479632381362182, 4591219392355102726, 4383693316163964934, 1, 4176695743692333062, 4546482797961924614, 4320995108413517830, 3493866281122132614, 0, 4564786462326722566, 1351, 3092671127470462842, 1347, 4457298780566835206, 1351, 3048563143849252802, 1351, 4610077412497485870, 1351, 3317974254472197810, 2705256007460927330, 4574563714731085830, 1351, 3417911064593102498, 2481074382121625554, 4113986347239207806, 3699153925153223606, 3101141765193529482, 2560340374652254538, 4285589578733056726, 1351, 3092653534756108506, 2335714546607282690, 4591666528251802182, 4239910846286787166, 2803789841386870922, 4610138761147953670, 4582809128824467694, 3290926267946735634, 2705229618636757234, 3618582689007542278, 3290583222604411422, 0, 1, 1, 1, 1, 1, 1, 1, 21, 4465030590889021446, 1, 4411313202720940038, 1, 3575167643431333894] ++ tail) = some tail from by
      intro tail
      rfl) suffix5113
  | decide +kernel

theorem ok_root_8_3_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.l T4_3.r T5_7.l suffix5113 = some suffix5113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5113
  | decide +kernel

theorem ok_root_8_3_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.l T4_3.r T5_7.r suffix5113 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.l T4_3.r T5_7.r ([0, 2255586537833412178, 1345718676865963506, 702557511356569330, 2003156261690508818, 1634740701396928106, 1948536921490937858, 2408752904450865338, 1516829073303140530, 1088890351880649522, 2129213070087186482] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_8_3_7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_7.l suffix5124 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_8_3_7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_7.r suffix5124 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_7.r ([0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 3773672237851017222, 2895514863119015942, 1152919289940265202, 2508504714351096278, 3372913612305633286, 3344920647160168454, 1, 2931841229313417454, 3880504902194139142, 0, 1, 3861743365228011526, 4096466741778432006, 1351, 9, 3834950680471109638, 9, 3700300096796041222, 1, 1, 1, 3934310836207656966, 1, 1, 1, 3880593435196604422, 4231038186214375430, 4068662455384547334, 4438520015568908294, 4131950009332531206, 9, 4032888963900825606, 9, 4042274209994072070, 1, 4158919054258028550, 4510753394220982278, 4267312904596570118, 9, 4132135178445512710, 9, 4204614722590752774, 3083969200674649338, 0, 3998288427126464862, 1351, 2670376120791025706, 1355, 9, 3120949740970082494, 1274516161242868250, 4494018465973698566, 1435, 2139206358088714346, 3647914504619475046, 3952701970664911750, 1355, 2903894265769326866, 1967294587567209258, 9, 1355, 9, 1661516812953860954, 4430399949996634702, 4610662562163929174, 3354632031009470522, 2543896077786151322, 3980176867866788694, 3908444901069275702, 2265306777378441738, 9, 3619384904966045702, 0, 2661626791446667974, 9, 2894933293246555322, 1508474316309392138, 9, 3426700993824539518, 2049134815560960490, 9, 4611612592951263646, 0, 4133783325017571334, 3954158961888911438, 1, 4610811950361592022, 2895229625710684298, 4611551508706934894, 2724673871145175242, 4610943716153491750, 4611516101667127510, 4052002813647765510, 3003898658394342610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_8_3_7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_7.l suffix5242 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_8_3_7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_7.r suffix5242 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_7.r ([0, 882701434548329098, 837578546111265706, 1823803923558345058] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_8_3_7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_7.l suffix5246 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_8_3_7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_7.r suffix5246 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_7.r ([4611272669123682818] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_8_3_7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_7.l suffix5247 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_8_3_7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_7.r suffix5247 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_8_3_7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_7.l suffix5247 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_8_3_7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_7.r suffix5247 = some suffix5249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_7.r ([0, 4132899481707921414] ++ tail) = some tail from by
      intro tail
      rfl) suffix5249
  | decide +kernel

theorem ok_root_8_3_7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_7.l suffix5249 = some suffix5249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5249
  | decide +kernel

theorem ok_root_8_3_7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_7.r suffix5249 = some suffix5249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5249
  | decide +kernel

theorem ok_root_8_3_7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_8.v).add T4_3.v).add T5_7.v) T1_5 T2_9 T3_8 T4_3 T5_7 suffix4812 = some suffix5249 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_9 T3_8 T4_3 T5_7 suffix4813 = some suffix5249
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4861)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4860)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4858)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4813)
            · exact ok_root_8_3_7_b0
            · exact ok_root_8_3_7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4858)
            · exact ok_root_8_3_7_b2
            · exact ok_root_8_3_7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4861)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4860)
            · exact ok_root_8_3_7_b4
            · exact ok_root_8_3_7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4861)
            · exact ok_root_8_3_7_b6
            · exact ok_root_8_3_7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4861)
            · exact ok_root_8_3_7_b8
            · exact ok_root_8_3_7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
            · exact ok_root_8_3_7_b10
            · exact ok_root_8_3_7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
            · exact ok_root_8_3_7_b12
            · exact ok_root_8_3_7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4862)
            · exact ok_root_8_3_7_b14
            · exact ok_root_8_3_7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5246)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4863)
            · exact ok_root_8_3_7_b16
            · exact ok_root_8_3_7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5113)
            · exact ok_root_8_3_7_b18
            · exact ok_root_8_3_7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5242)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5124)
            · exact ok_root_8_3_7_b20
            · exact ok_root_8_3_7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5242)
            · exact ok_root_8_3_7_b22
            · exact ok_root_8_3_7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5247)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5246)
            · exact ok_root_8_3_7_b24
            · exact ok_root_8_3_7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5247)
            · exact ok_root_8_3_7_b26
            · exact ok_root_8_3_7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5249)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5247)
            · exact ok_root_8_3_7_b28
            · exact ok_root_8_3_7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5249)
            · exact ok_root_8_3_7_b30
            · exact ok_root_8_3_7_b31

theorem ok_root_8_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_8.l suffix5250 = some suffix5331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_8.l ([0, 1, 1016690411715698694, 1, 1, 0, 1, 9, 1, 9, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 9, 1, 9, 1, 1, 1, 9, 1, 9, 1, 9, 1, 1, 1, 9, 9, 0, 1, 9, 1, 9, 1, 9, 1, 21, 1, 9, 1, 9, 1, 9, 1, 1, 9, 592761480334992554, 9, 1, 9, 8143047310526050, 9, 1, 9, 1, 9, 1, 9, 1, 9, 9, 2632629975472881670, 1929840122691592198, 701874102286319702, 313715513787311474, 1, 9, 2029849960943321094, 9, 1, 1, 1652317800448463030, 989545385364731202] ++ tail) = some tail from by
      intro tail
      rfl) suffix5331
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_8.r suffix5331 = some suffix5332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.l T4_3.l T5_8.r ([916669995194770498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5332
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_8.l suffix5332 = some suffix5342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_8.l ([0, 8081122346755658, 8018905660737050, 9, 7886718881859986, 8204233028978730, 728849473318307234, 9, 270001817684653970, 8054579783448938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5342
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_8.r suffix5342 = some suffix5343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.l T4_3.r T5_8.r ([7461083755055186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5343
  | decide +kernel

theorem ok_root_8_3_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_8.l suffix5343 = some suffix5344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_8.l ([544935548633584430] ++ tail) = some tail from by
      intro tail
      rfl) suffix5344
  | decide +kernel

theorem ok_root_8_3_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_8.r suffix5344 = some suffix5344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5344
  | decide +kernel

theorem ok_root_8_3_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_8.l suffix5344 = some suffix5345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_8.l ([8230930796542234] ++ tail) = some tail from by
      intro tail
      rfl) suffix5345
  | decide +kernel

theorem ok_root_8_3_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_8.r suffix5345 = some suffix5345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_8.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5345
  | decide +kernel

theorem ok_root_8_3_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_8.l suffix5345 = some suffix5346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_8.l ([2417072014416601094] ++ tail) = some tail from by
      intro tail
      rfl) suffix5346
  | decide +kernel

theorem ok_root_8_3_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_8.r suffix5346 = some suffix5347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.l T4_3.l T5_8.r ([1489031441731499314] ++ tail) = some tail from by
      intro tail
      rfl) suffix5347
  | decide +kernel

theorem ok_root_8_3_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_8.l suffix5347 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_8.l ([890979317601166882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_8_3_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_8.r suffix5348 = some suffix5349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.l T4_3.r T5_8.r ([322994103435393482] ++ tail) = some tail from by
      intro tail
      rfl) suffix5349
  | decide +kernel

theorem ok_root_8_3_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_8.l suffix5349 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_8.l ([2282008185952802618] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_3_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_8.r suffix5350 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_3_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_8.l suffix5350 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_8.r suffix5350 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_8.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_3_8_b16_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.l T5_8.l.l suffix5351 = some suffix5384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.l T5_8.l.l ([0, 1, 9, 1, 9, 1, 1, 1, 2865788082142208006, 1, 9, 1, 9, 1, 9, 1, 9, 1, 9, 3563510994983452678, 9, 1, 3482429296648650758, 3464739941188812806, 3099451607460020230, 1, 9, 1, 9, 1, 1, 1, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5384
  | decide +kernel

theorem ok_root_8_3_8_b16_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.l T5_8.l.r suffix5384 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.l T5_8.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_8_3_8_b16_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.r T5_8.l.l suffix5385 = some suffix5418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_5.r.l T2_9.l.l T3_8.l.l T4_3.l.r T5_8.l.l ([0, 2802789343153840134, 9, 1015403970412590410, 9, 1339, 9, 94224805014741338, 9, 1, 9, 1731986037882885062, 9, 1, 9, 998959803355178162, 9, 3198423726018064390, 9, 1658828802882492130, 9, 1347, 9, 836218201111847678, 9, 3491716021616013318, 9, 2217794125912536610, 9, 2768047207556567122, 9, 1714085859112834698, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5418
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_09
