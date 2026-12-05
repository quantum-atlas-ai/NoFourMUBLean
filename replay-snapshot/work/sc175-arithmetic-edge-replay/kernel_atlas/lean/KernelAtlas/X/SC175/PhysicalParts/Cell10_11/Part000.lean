import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_11.v).add v.v) T1_10 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2668673057334758774, 3155009040557804514, 1834985042616705022, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2830529965245885942, 0, 0, 3280502899705613750, 0, 13, 3817020594294577970, 13, 3807899045981428610, 4041725586430041454, 3924711659288927382, 4149416153518825086, 3861327219213212902, 13, 3307946710353509814, 0, 13, 3835078973043263890, 3889201333203847202, 13, 3790042976845089106, 3871257303488997194, 13, 13, 4248979129829907282, 4447225474615475130, 4609592623551957498, 4302776034846030738, 4609275912798267618, 0, 3708354443318663834, 4320834604119390602, 21, 3807240224212261458, 4338664490833967330, 13, 13, 3645505920798038762, 3942866297834395946, 3779753038772706082, 21, 3518895760508722182, 4257300861870414746, 0, 21, 21, 21, 4078150208055363274, 4348603679668929542, 21, 4608766375653058762, 13, 0, 13, 13, 1, 3510555917383269622, 0, 13, 3817108554231941650, 0, 4069644385218757890, 4609883615053301258, 0, 3582763680724425522, 3492208620060285858, 3190967710158691862, 0, 3871336468714994274, 2963364776477043326, 3871283692324575794, 0, 3475098866680047290, 3502252405621941586, 3263570421773932530, 3200713540727416450, 13, 2984461593876883450, 3691113319194523602, 3344591234684844426, 3862135755984705290, 3907400450266621178, 3610092506668472498, 3886602987800176526, 3416552071440361274, 3475265992045389186, 3101476019493558450, 3038698303133394682, 3236391430133914290, 0, 5, 17, 5, 3089466377875495218, 5, 2588382321514461930, 2273592141795264842, 3182356094199761434, 0, 13, 13, 0, 3979062872419343298, 4610243516701375630, 0, 3771545438151252578, 3519106901260376730, 3933446403753253338, 5, 3451684813835082402, 3443318582916701026, 3307797933503552298, 3690743995350178410, 3001606308861320050, 3145888171909192538, 3518702787519060778, 3950863436266609378, 3491707672380578658, 3226302788405304314, 3609038074471783426, 3064296441418620022, 0, 4402215867555969290, 3564793185479695114, 3898964996071905682, 4610086114182453842, 4610455648467372014, 4335925303407811758, 4611247433858009490, 3475072478098610538, 4336029662524308558, 4611299020711364930, 3909045316820672442, 3841566638597012178, 4609413826839825314, 21, 3977920467011902370, 4608574590343654010, 4231105708990406414, 4609874693591256690, 4609479376653100898, 3840111495086612478, 4038731759034186870, 0, 5, 5, 0, 5, 3778433840477903782, 5, 2434917607707516110, 2976876133192703030, 63012497770995710, 5, 3917034509241130214, 2182075171173572414, 3377050476096282230, 0, 13, 13, 2597116841944038486, 1, 2956798199097990734, 2290398082593988246, 13, 0, 13, 13, 2453309516470561466, 2228705678252370122, 3056422429679242542, 2877031238197287218, 2975811320606175230, 3377264885159710130, 13, 378034729508417534, 1646876181943664638, 0, 1382072929881472630, 783622493215493206, 890509433057878014, 2729133936277831638, 0, 0, 3529964495913034614, 3003131300348830874, 0, 17, 17, 17, 1706860064304146810, 4174244265056020334, 0, 3701956286838855818, 3039926716766423370, 8864675176098738, 9, 9, 2985082659630147930, 0, 576457986863692178, 9, 0, 0, 1904281110368492474, 1805000406342835558, 0, 873696181376993970, 999015002283412242, 179351116959181746, 0, 2687565314348721722, 1490687392807639626] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add v.v) T1_10 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix219 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix219 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix219 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix221 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([4422965849550687130, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix223 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 3897733544226864034, 13, 3887847671737621822, 3465220853812821454, 3725866682490264982, 0, 13, 3826001405270960266, 3889333274788267426, 4005960672664184538, 4060496449167827606, 13, 13, 13, 3511162847380161746, 4491408249900370802, 0, 3942119634940992002, 4410502380114966578, 21, 13, 3825421327800490578, 4176824857491126338, 3978306409598146978, 4311704362642183994, 3914584079588137706, 21, 21, 3725779980169255810, 4599174323238869634, 3959628648759171850, 4607935583992756514, 0, 21, 21, 21, 4357188667217012098, 4609662924730991174, 4609179226159309830, 21, 21, 4608973365428910606, 21, 21, 21, 4607776936164145674, 4608608286447625290, 13, 0, 13, 13, 13, 13, 3451552361439304854, 4059564063758588762, 3797969004769844138, 4608528306902800770, 13, 13, 13, 13, 0, 13, 13, 13, 13, 4465226676676561898, 4609760092281180950, 4608770458507696546, 4609364629484634510, 13, 13, 0, 13, 4608269371713582978, 13, 0, 13, 4608678543912518606, 13, 0, 4123863502817665614, 4609734262271927078, 4384966726789178514, 4610067569602482262] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_11 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix309 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([0, 3582526340923923250, 3681236260170504954, 3272208184827902786, 3434135461441501882, 3527824181204884450, 3226285745681472290, 3662321073656962078, 3351894134544669530, 3406700799500230078, 2902412939438857294, 3725831910853713286, 3208156379940396062] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.l suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.l ([3979211753983809954] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.r suffix324 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.r ([0, 3610154079026963962, 3619319607746856034, 3452607257023280946, 3389767968179594642, 3754216490628662522, 3763417203729048382, 3646156487993046610, 3592341990590170226, 13, 13, 3173507225210849090, 3155642360048330210, 3493148449511671122, 3529300391690716118, 3362570448714106482, 3344714379669783794, 4078176596854183442, 4114460480185631678, 3835043892789983170, 0, 3583106093226902898, 7, 7, 7, 7, 3362596837102339466, 3110500811102463650, 17, 7, 7, 7, 7, 21, 3618932717687494290, 3700296440427742330, 7, 7, 7, 7, 3628115701238310226, 3691350813656744838, 3335513666896271018, 3326761553945535698, 3871142955466327210, 7, 7, 7, 4267169537512690930, 4366556506378404374, 3996936173842421442, 4195481293289718710, 3610092506342245978, 3664329215615763562, 3389521677859567554, 3353747967127913930, 3826159735465649474, 3880414036950401822, 3682070935852971706, 3655313220485874818] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.l suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.l ([3299195671894039114] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.r suffix385 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.r ([0, 5, 3047723094984738594, 5, 5, 3466056569421510658, 3362790351106622978, 5, 2975766656452016218, 2903440781308950714, 2786567092987930450, 17, 3182505628648962026, 3083637542769575506, 5, 2651542667393898570, 3398274237310441922, 0, 7, 7, 7, 7, 7, 17, 7, 7, 7, 7, 7, 5, 7, 7, 7, 7, 7, 2966385623294466138, 2840636676963182210, 5, 17, 7, 7, 7, 7, 5, 2724574293299042598, 3681675704480667850, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3047424028290873810, 0, 17, 17, 7, 7, 7, 7, 17, 17, 17, 17, 1011, 17, 2066189065229261426, 17, 7, 7, 7, 7, 1011, 17, 1011, 17, 1011, 1011, 1011, 1011, 5, 1832529649885092714, 3389363528850094242, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2866955300575910562, 0, 7, 7, 7, 7, 7, 7, 7, 2345214330025023882, 7, 17, 7, 7, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 1011, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.l suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.l ([4240095171779459146] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.r suffix579 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.r ([0, 3889218926601610538, 3826450006502179598, 3637228453282645066, 3556137271853147522, 3538307591087915982, 21, 21, 4176834065901278642, 4555531837880320462, 4078246965531821038, 4123538048226976118, 3952084672184292746, 3979414064166789878, 4141007347094004818, 4348542108053610734] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.l suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.l ([3451975213619616170] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.r suffix596 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.r ([0, 3672976024884803354, 3691368406127420578, 5, 3389680205378877186, 3727028257024529842, 3452554480649606914, 3371718385465779506, 5, 3101634349478311698, 3700059023501858306, 3664311623907574742, 3434223895321131026, 3493148544520328642, 3915537635820689362, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 4140366013986649802, 4482999856114238198, 5, 4140506867439031850, 3654777028680890258, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3280925895342168498, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3888674135803057794, 4150251946371228470, 3600321009485461682, 0, 7, 7, 7, 7, 7, 7, 5, 7, 3726746601659536906, 7, 5, 7, 7, 7, 7, 7, 7, 7, 5, 7, 7, 7, 7, 7, 3879526242009839146, 7, 3681236166117947330, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.l suffix753 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.l ([3263359315004860770] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.r suffix754 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.r ([0, 13, 13, 13, 3137610369311081802, 13, 13, 2957422403926689746, 2957607121553565242, 13, 13, 3245494450538227418, 3254686367453390098, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.l suffix771 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.l ([3092468820313643778] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.r suffix772 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.r ([0, 2903396800718399450, 2858510337791665802, 2561299151166560666, 2399385068508571714, 2561307947033311634, 2399473029095180298, 1859129035536358486, 1364269637504682762, 2975384026221500538, 2876559920706651826, 2516175331585645250, 2219390617078716722, 2597283967335221354, 2543429887505295106, 2093113905802713698, 1859225791898298650] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.l suffix789 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.l ([3434390547930064954] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.r suffix790 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.r ([0, 3299564034270528962, 3317701577931711578, 3484150046417134786, 3493297983018025782, 3628177273520891002, 3700401993133769358, 3511066091190601154, 3529282799571731406, 3853278090153009942, 3799155729988256890, 3808400423495148110, 13, 13, 13, 3209676759400285298, 13, 3398599245616121074, 3452791974550217526] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.l ([3452484111938255346] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.r suffix810 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.r ([0, 3155475234649507594, 3119595970985911698, 2930374418411182266, 2813491934005561138, 3407544872495998490, 3371691997119882362, 3245388983773616082, 3182575997368411658, 2921393606924715794, 2921499159881967074, 2588373525095565130, 3146476831353898562, 3155598379667317994, 2975366434035681194, 2921463975777969738, 3353457696669808482, 3290653592114472290, 2984145244351969650, 0, 2822305619456800762, 7, 2534145663731079562, 7, 3110360073831954258, 7, 2867157043948189898, 7, 2624296769257949162, 2570394310983362298, 2336171946373142874, 17, 2903344024378345290, 479, 2678225615820003498, 479, 7, 7, 2524962791723809298, 7, 7, 7, 2902966196339464490, 7, 1011, 1011, 1011, 479, 2975331249831290730, 7, 479, 479, 3654952684253795906, 3673257250486060006, 3335091935550822490, 0, 3362385748342871722, 7, 3146151608325986330, 7, 3573879094868248066, 479, 3380127768616122226, 479, 3155396070005212850, 479, 479, 479, 3389442513207248394, 479, 3236267452489684826, 479, 3461218898648372938, 7, 479, 7, 3690700263994119698, 7, 3483438147449788322, 7, 479, 479, 479, 479, 3519862304798754298, 479, 479, 479, 2948380020450862946, 2930541543533913554, 2624235196782508338, 2489369100134303650, 3263464868725220946, 3263640790342935698, 3065315298703587346, 2993486385569490506] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.l suffix906 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.l ([0, 3644996687723764314, 4140348207026673994, 5, 3645084597114378794, 3788856909411392018, 4293189299794458778, 3518755529893616250, 3860967219928242610, 3492225701875030698, 3861625917831051626, 3199544858935040762, 3451851540447369866, 3699153893377186346, 4032507814542121074, 3397474630078831250, 3735279327252584906, 3644557389627136762, 4148700874287356514, 5, 3689580260396899058, 3788378046084422354, 4400489200399423970, 3545377317566028530, 3896402924586146450, 3433213370566712186, 3923938277890988818, 3181135168538680210, 3397228605460192154, 3635585194481687314, 4256804548544305706, 3379038542830246706, 3698626818924878554] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_2_7_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix940 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_2_7_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r ([4609888601564149342] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_2_7_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix965 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l ([0, 411, 21, 5, 5, 411, 411, 5, 3888287391177652202, 411, 411, 411, 3424935315578960058, 411, 411, 411, 411, 411, 411, 411, 5, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_2_7_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix998 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r ([0, 21, 21, 4610777251615987726, 21, 21, 21, 7, 7, 4024063161514616098, 21, 4611256118877165790, 4611489292337547062, 411, 21, 4610706625446618990, 7, 21, 21, 21, 411, 21, 21, 21, 411, 21, 411, 4610887141999634510, 411, 411, 411, 4610451929021069082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_2_7_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l ([4608616946304013778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_2_7_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_2_7_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1032 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l ([0, 411, 21, 5, 7, 21, 21, 7, 411, 411, 411, 411, 411, 411, 3870167576990808074, 7, 411, 411, 411, 411, 21, 21, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_2_7_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1062 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r ([0, 7, 7, 7, 7, 7, 7, 411, 7, 7, 7, 7, 7, 7, 7, 21, 7, 7, 7, 411, 411, 411, 7, 411, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_2_7_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1088 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_2_7_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1121 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r ([4610428702073796374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_2_7_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1122 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_2_7_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1155 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r ([0, 411, 3691500347003519694, 1011, 4147811692686895082, 411, 4060514041705972238, 411, 4611532933731206750, 411, 3200946636950078294, 1011, 2633800947073139986, 411, 3574468329318007446, 411, 1011, 411, 411, 411, 4611436339195205930, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_2_7_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1188 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_2_7_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1218 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r ([4609548696049041902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_2_7_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1219 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_2_7_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1252 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r ([0, 411, 4375537317396226358, 7, 7, 411, 7, 7, 7, 411, 411, 411, 1011, 411, 4195534069697659142, 411, 7, 411, 411, 411, 411, 411, 411, 411, 7, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_2_7_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix1285 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l ([4608974241681123742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_2_7_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix1286 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_2_7_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix1287 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l ([4609176912378964874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_2_7_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix1288 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 411, 21, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_2_7_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1302 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_7_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1303 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel

theorem ok_root_2_7_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1304 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l ([4607540639939311954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_2_7_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1305 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r ([0, 411, 21, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_2_7_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1319 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_2_7_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1351 = some suffix1365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1365
  | decide +kernel

theorem ok_root_2_7_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1365 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_2_7_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1398 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_2_7_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1430 = some suffix1456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1456
  | decide +kernel

theorem ok_root_2_7_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1456 = some suffix1470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1470
  | decide +kernel

theorem ok_root_2_7_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1470 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_2_7_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1503 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.r suffix939 = some suffix1536 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.r suffix940 = some suffix1536
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_2_7_2_b17_b0
            · exact ok_root_2_7_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_2_7_2_b17_b2
            · exact ok_root_2_7_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_2_7_2_b17_b4
            · exact ok_root_2_7_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
            · exact ok_root_2_7_2_b17_b6
            · exact ok_root_2_7_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_2_7_2_b17_b8
            · exact ok_root_2_7_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_2_7_2_b17_b10
            · exact ok_root_2_7_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_2_7_2_b17_b12
            · exact ok_root_2_7_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
            · exact ok_root_2_7_2_b17_b14
            · exact ok_root_2_7_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_7_2_b17_b16
            · exact ok_root_2_7_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_2_7_2_b17_b18
            · exact ok_root_2_7_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
            · exact ok_root_2_7_2_b17_b20
            · exact ok_root_2_7_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
            · exact ok_root_2_7_2_b17_b22
            · exact ok_root_2_7_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_2_7_2_b17_b24
            · exact ok_root_2_7_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_2_7_2_b17_b26
            · exact ok_root_2_7_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_7_2_b17_b28
            · exact ok_root_2_7_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_2_7_2_b17_b30
            · exact ok_root_2_7_2_b17_b31

theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_2.l suffix1536 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_2.l ([0, 5, 5, 5, 5, 2983539245462854474, 5, 5, 3271488206868060842, 5, 5, 5, 5, 2974057692470975494, 3153981895616764754, 3279985850884037474, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_2_7_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.l suffix1554 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.l ([0, 5, 5, 5, 5, 5, 5, 1011, 5, 5, 5, 5, 5, 5, 5, 411, 411, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_2_7_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.r suffix1572 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.r ([0, 5, 4611564729025005458, 7, 7, 7, 7, 4070982819751401986, 4134301546572056654, 5, 3571351906817374566, 7, 7, 7, 7, 5, 4610250211762223302, 4610514102874777430, 5, 4367619090672523366, 4295701345119247158, 4611454678612535706, 5, 3944953046701710006, 4610610443436714442, 4610891956749834242, 5, 4228385364756142406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_2_7_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.l suffix1600 = some suffix1601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1601
  | decide +kernel

theorem ok_root_2_7_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.r suffix1601 = some suffix1607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.r ([0, 7, 5, 7, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1607
  | decide +kernel

theorem ok_root_2_7_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.l suffix1607 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.l ([3771027245959748034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
