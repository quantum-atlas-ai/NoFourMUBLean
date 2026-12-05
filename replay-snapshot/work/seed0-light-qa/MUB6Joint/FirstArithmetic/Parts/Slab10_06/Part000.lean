import MUB6Joint.FirstArithmetic.Parts.Slab10_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_6.v).add v.v) T1_10 T2_6 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_0.v).add v.v) T1_10 T2_6 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([2233792272495881598, 2666137690552069278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix2 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([1558249924187332474, 2558051531414948990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix4 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix5 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([0, 0, 2801245646620500966, 3116602606993343834, 0, 17, 17, 2315613531530121254, 1756648903982649350, 17, 17, 0, 17, 17, 17, 17, 3161533470488056502, 0, 17, 17, 4093778643085158346, 4463073716853148594, 4607530901671220046, 4607390588646135330, 4607566655540869818, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 1928898043451842862, 2399, 1640417459685073494, 2399, 2109498883799146502, 3796681625803157534, 1830047403687714822, 2407, 17, 17, 17, 17, 5, 3463274154751300826, 1631101486643007734, 3242598261956532226, 17, 17, 17, 17, 17, 4012714477445206646, 2756931891652878342, 3850585199551915314, 17, 17, 17, 17, 0, 2399, 4400023596519796086, 2399, 4237999794685128398, 2399, 4463504561481362518, 2399, 4067460730854165758, 17, 17, 17, 17, 4237893306013899450, 4400251684760132926, 4102785668893293766, 4049252663679544750, 17, 17, 17, 17, 4445059782485551170, 4607277183116438442, 4345980839363430970, 4364258888156409006, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3644314453990564350, 0, 5, 2235063360057749510, 5, 3053861388355637254, 0, 3545007348529492046, 4553391021236418250, 0, 5, 3464729693029134702, 5, 2407, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2811875749981630470, 4355383263024279558, 2811664935672713222, 4544139069126201878, 5, 5, 4103867580706451990, 5, 17, 5, 17, 5, 5, 0, 4562926174199609186, 4301893617967151858, 2407, 3968794654776683442, 5, 4212186422762240482, 4113186421567510594, 3906038714361617074, 4355531721190406482, 4265671160872917986, 4166407302657309490, 3959611404812590174, 5, 5, 5, 3905880255838288738, 4607575941537224450, 4562663055559809698, 4607470662770202890, 4211611172021758834, 4608050518051059162, 21, 4526942018718005186, 4121881986584287866, 17, 17, 4535131361835883130, 4202419125964663846, 5, 4490640328067111210, 4112707541303139114, 5, 3950907559098841186, 5, 3904626354661652818, 3035476367572465498, 3805547715865967426, 5, 5, 4282929844262893042, 3733491334270989206, 4219879809271347290, 3887237934499230174, 4400498516531484458, 17, 17, 4120800093408205042, 17, 17, 17, 2413936257357354986, 2864295841776482674, 17, 17, 2990397705302774858, 3305649463916549794, 17, 0, 3715475382395504922, 0, 17, 17, 4463073167105993894, 4157171920379071982, 4004533172135521886, 17, 17, 4382509664804417534, 0, 4607768484325538818, 3851665828553427990, 3770807674727009542, 3707959555724024578, 3941218671224216854, 4094332889526692754, 21, 17, 3897039967601929774, 17, 3607389366805585038, 17, 3823563127676771042] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

noncomputable def run_root_0_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_0.v).add T4_9.v).add v.v) T1_10 T2_6 T3_0 T4_9 v

theorem ok_root_0_9_0 : run_root_0_9 T5_0 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_1 : run_root_0_9 T5_1 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_2 : run_root_0_9 T5_2 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_3 : run_root_0_9 T5_3 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_4 : run_root_0_9 T5_4 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_5 : run_root_0_9 T5_5 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_6 : run_root_0_9 T5_6 suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_0_9_7 : run_root_0_9 T5_7 suffix226 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_0_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.l T4_9.l T5_8.l suffix228 = some suffix230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.l T4_9.l T5_8.l ([0, 842181521987834430] ++ tail) = some tail from by
      intro tail
      rfl) suffix230
  | decide +kernel

theorem ok_root_0_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.l T4_9.l T5_8.r suffix230 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.l T4_9.l T5_8.r ([0, 17, 3125505564308704646, 0, 1171621611822605338, 2411, 869766473505523586, 2540038501976059278, 1244100842591629318, 2411, 500506488334123806, 2411, 17, 17, 17, 932340578513490590, 2411, 499907606500136738, 2765217473353411974, 17, 17, 17, 2702168245391646782, 3679448683791173570, 2440959741206471646, 3508312129413540394, 17, 17, 17, 17, 0, 2411, 3896043002612682526, 3499454097786695678, 3635054195270127438, 2411, 3788422435119222134, 2411, 3572399298255834574, 17, 17, 17, 17, 3823738714244124206, 3788246375819980286, 3472774791636307614, 3581239251484225078, 17, 17, 17, 17, 4237894671250361366, 4067267706433596734, 3976870722300751190, 3833265303893216678, 17, 17, 17, 17, 0, 2323901075475116030, 464653612030191690, 2603431625188961974, 2342618524958428998, 2513016185741406198, 3323664733225167958, 17, 0, 3171069505474129918, 3432576964351627118, 3216536072093994550, 3396868941260500486, 3009520057176010366, 3243843353902788142, 3216298422963760878, 3414729296473083486, 3009308830684557086, 3261712522388246142, 17, 3652893024106663406, 3644263696074632686, 3405406133653900878, 3473250072716701214, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_0_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.l T4_9.r T5_8.l suffix323 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_0_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.l T4_9.r T5_8.r suffix323 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.l T4_9.r T5_8.r ([0, 2748293789682208038] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_0_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.r T4_9.l T5_8.l suffix325 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.r T4_9.l T5_8.l ([0, 1793570365138530806, 1343245968312628394, 5, 5, 5, 2918340502216413398, 2567060039822996262, 3018325188652560494, 2784103037818368702] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.r T4_9.l T5_8.r suffix335 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.r T4_9.l T5_8.r ([0, 0, 1839441346674995206, 2411, 1334792438451007814, 2411, 5, 5, 5, 5, 5, 3243292825793591490, 5, 3107938914938125242, 5, 5, 5, 5, 2802301941117579270, 4291937867308463482, 2747555903828406278, 4039736592530897026, 5, 4157691191053251594, 5, 3995500331927385746, 5, 3877606246550280170, 2612095487103849398, 3688455336633801242, 5, 5, 5, 5, 0, 2407, 3725710423629737022, 2411, 3536647337649204382, 3725973980003613106, 3689936507150224202, 3460332211250805418, 3518852652486945722, 3752340389096602662, 3725556371742887110, 3459782575695850694, 3545513687746555150, 5, 3698802857247554514, 3460138533995690866, 3527727807267236902, 4211391587523906210, 3959568060002167822, 3851341232104688546, 3752534504437664894, 4094799005147691338, 3887804911742429978, 3788690733136833106, 3707748999246834586, 4193104312562416570, 3959400813975784598, 3851085973608516726, 3761383270938914030, 4085545334899841618, 3896658067700231082, 3788475074239093538, 3716615357934103558, 0, 879718288672683242, 2784405977786669946, 2541370004892200078, 5, 2920023616017504626, 5, 2685871791564700338, 5, 2729997469520157950, 2478015947331468726, 5, 5, 5, 2450072543826416534, 3553708506822322874, 3180217549466512386, 5, 3518347607283153098, 5, 3207753233341667890, 2323865410995623634, 3490297193119685670, 3152835135794933046, 5, 5, 5, 0, 3225925549208284310, 3379100610017619182, 3045860814849912062, 9, 3253219559568526170, 9, 9, 9, 3234730292294782270, 3396974176549580102, 3045684764140588430, 3261936633781988726, 3253043500269247482, 3397185110983617638, 3090975623773891678, 9, 3581292440359259214, 3581494544340208854, 3378762441472502990, 9, 3554600412615846674, 9, 9, 9, 3590070803756625150, 3599359314779155766, 3378560019663981926, 3459844534893456750, 3554411167766973370, 3572579429184621654, 3369864824013761582, 9, 3090852616482059762, 3433170004847540642, 2901631397833734082, 3181056609983109674, 2783380787435665706, 3553575289822641222, 2522286701280230042, 3189223799534320694, 5, 3491193200540662474, 5, 3216676234058005242, 3553347666177545690, 3940894358243711498, 3359693152070629330, 3499990238454971050, 3671039081132848266, 3743421803607275738, 3463882525733025418, 3432875842537240986, 17, 17, 17, 17, 5, 3877799544909240866, 3314797201963612218, 3517889969928034946] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_0_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.r T4_9.r T5_8.l suffix490 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_0.r T4_9.r T5_8.l ([2063342434938517274] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_0_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.r T4_9.r T5_8.r suffix491 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_0.r T4_9.r T5_8.r ([0, 2261914066538281594, 2910717779096087426, 2640545919358654706, 3018988733487766130, 9, 2225154953448520642, 2955291860227357750, 5, 3045658367272270610, 3035706726184237394, 3243540180752132866, 3135383644290095098, 3243843474162850298, 9, 17, 3152738155568822578, 3324446386672769714, 3171464805549906642] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_0_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.l T4_9.l T5_8.l suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_0_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.l T4_9.l T5_8.r suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.l T4_9.l T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_0_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.l T4_9.r T5_8.l suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_0_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.l T4_9.r T5_8.r suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_0_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.r T4_9.l T5_8.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.r T4_9.l T5_8.l ([2350886111003121794] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_0_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.r T4_9.l T5_8.r suffix512 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.r T4_9.l T5_8.r ([0, 5, 17, 17, 5, 5, 5, 5, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_0_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.r T4_9.r T5_8.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_0_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.r T4_9.r T5_8.r suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_0.r T4_9.r T5_8.r ([2945361217746590298] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_0_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.l T4_9.l T5_8.l suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_0_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.l T4_9.l T5_8.r suffix522 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.l T4_9.l T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.l T4_9.r T5_8.l suffix523 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.l T4_9.r T5_8.r suffix523 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.r T4_9.l T5_8.l suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.r T4_9.l T5_8.l ([2918340179221312962] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_0_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.r T4_9.l T5_8.r suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.r T4_9.l T5_8.r ([3242599257034471506] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_0_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.r T4_9.r T5_8.l suffix525 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_0_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.r T4_9.r T5_8.r suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_0.r T4_9.r T5_8.r ([3368700037541353706] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_0_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.l T4_9.l T5_8.l suffix526 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_0_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.l T4_9.l T5_8.r suffix526 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.l T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_0_9_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.l T4_9.r T5_8.l suffix526 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_0_9_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.l T4_9.r T5_8.r suffix526 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_0_9_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.r T4_9.l T5_8.l suffix526 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.r T4_9.l T5_8.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_0_9_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.r T4_9.l T5_8.r suffix527 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.r T4_9.l T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_0_9_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.r T4_9.r T5_8.l suffix528 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_0_9_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.r T4_9.r T5_8.r suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_0.r T4_9.r T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_0_9_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_0.v).add T4_9.v).add T5_8.v) T1_10 T2_6 T3_0 T4_9 T5_8 suffix227 = some suffix529 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_6 T3_0 T4_9 T5_8 suffix228 = some suffix529
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix510)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix325)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix323)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix230)
            · exact ok_root_0_9_8_b0
            · exact ok_root_0_9_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix323)
            · exact ok_root_0_9_8_b2
            · exact ok_root_0_9_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix490)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_9_8_b4
            · exact ok_root_0_9_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix491)
            · exact ok_root_0_9_8_b6
            · exact ok_root_0_9_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix511)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix511)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix510)
            · exact ok_root_0_9_8_b8
            · exact ok_root_0_9_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix511)
            · exact ok_root_0_9_8_b10
            · exact ok_root_0_9_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_0_9_8_b12
            · exact ok_root_0_9_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_0_9_8_b14
            · exact ok_root_0_9_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_0_9_8_b16
            · exact ok_root_0_9_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_0_9_8_b18
            · exact ok_root_0_9_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix525)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix524)
            · exact ok_root_0_9_8_b20
            · exact ok_root_0_9_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix525)
            · exact ok_root_0_9_8_b22
            · exact ok_root_0_9_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_0_9_8_b24
            · exact ok_root_0_9_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_0_9_8_b26
            · exact ok_root_0_9_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix528)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix527)
            · exact ok_root_0_9_8_b28
            · exact ok_root_0_9_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix528)
            · exact ok_root_0_9_8_b30
            · exact ok_root_0_9_8_b31

theorem ok_root_0_9_9 : run_root_0_9 T5_9 suffix529 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_9 ([0, 0, 3859706290899030014, 3626292822764252542, 3662572119455591894, 3324828870689443134, 3442098202472738174, 17, 3414456574640205230, 17, 3590097286524857598, 3824688417411862190, 1824757427213799422, 0, 3491611264066350094, 3527771890811276470, 3289081394028620802, 3370242824085269630, 3433328257212066602, 3451412947156085754, 3271242831480384306, 9, 3563277320295890086, 3572552748847910126, 3351801849424358502, 3424057278245637278, 3482559869598473146, 3491742982123433014, 3325022058318994330, 3379205948385881082, 3689378522178866106, 3599583426172808326, 3464405334895635394, 3451105470447184982, 3563642641624025810, 21, 3388099124848904938, 9, 17, 17, 17, 3644315922878069626, 3459826796679207778, 3424048593821854690, 3460367378442439886, 0, 9, 9, 9, 9, 9, 3198798338198514750, 3207990169507470210, 9, 9, 9, 9, 9, 9, 9, 17, 3342834447336627026, 9, 9, 3307324405057162262, 17, 3351089503329131534, 3297275135068191578, 3405990240617122770, 17, 3351362542989753082, 3270517626252835490, 3279986328332995538, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_0_9_10 : run_root_0_9 T5_10 suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_0_9_11 : run_root_0_9 T5_11 suffix605 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix226 = some suffix605 := by
  have h12 : allH [] run_root_0_9 suffix605 = some suffix605 := rfl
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

theorem ok_root_0_10 : run_root_0 T4_10 suffix605 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 2703293072270547530, 0, 3108990451780045546, 9, 3315650362369833586, 3424769856268815670] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix612 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix612 := by
  have h12 : allH [] run_root_0 suffix612 = some suffix612 := rfl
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

theorem ok_root_1 : run_root T3_1 suffix612 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 3482700564951725314, 0, 3555030648080243386, 1199204972957266318, 0, 2496158190828254450, 0, 5, 5, 5, 5, 5, 5, 3653758666176714746, 5, 3406139988947302610, 5, 5, 5, 2559072383205897786, 0, 5, 5, 5, 5, 9, 9, 5, 5, 5, 5, 5, 2891713708864567762, 3053825831852833250, 3243047943141259194, 3071875999378437530, 3225244461885593682, 3144575441239144458, 2999404662743554322, 3161534214617012538, 5, 0, 4609540166988392082, 3289468104293985258, 3127057532358564434, 9, 9, 3171587607254940474, 3189602160383236778, 3262103785319623482, 5, 3126741079168309834, 3135765870609152506, 9, 9, 3215981952594656010, 3225138642481142394, 3180775315394878234, 3081419312950819378, 0, 0, 3072750771867359498, 3233943462877264394, 3387479524277631042, 3360774525732550634, 3431750089087711530, 5, 0, 9, 9, 3324710157794212450, 9, 9, 9, 3432286547254786594, 9, 3297548037290129850, 9, 3681649805963812862, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix693 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3073269338401141582, 3875951042768139202, 0, 0, 0, 0, 4300944018515213138, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix701 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4013646620291238754, 0, 0, 0, 0, 4237894345042971378, 4282930178091465266, 3607390501133069002] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix709 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([9, 1605304576547830242, 2050230060920599550, 0, 3316886290748180578, 3734964592093579834] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix715 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1044833541666821162, 1643504291344856434, 8934718640141722, 7276089863686530, 807677072804672538, 6837513649345510, 1, 0, 4610557774610788982, 4250911849356689894] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_6.v).add v.v) T1_10 T2_6 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([1562316586183786502] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix726 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([8741995505373254] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix727 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

noncomputable def run_root_6_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_6.v).add T4_8.v).add v.v) T1_10 T2_6 T3_6 T4_8 v

theorem ok_root_6_8_0 : run_root_6_8 T5_0 suffix728 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_0 ([0, 2507464556995985414, 3192555455958810630, 0, 3835308861168934918, 3771598957874757638, 4402374196322689638, 4490146286559974054, 4365465790710170534, 4608739910782706446, 3460666732419612678, 4420257443425861638, 4192857063643304374, 4608172949246861422, 4608520673967653126, 4610173390519074854, 0, 4130827684872560646] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_1 : run_root_6_8 T5_1 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_2 : run_root_6_8 T5_2 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_3 : run_root_6_8 T5_3 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_4 : run_root_6_8 T5_4 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_5 : run_root_6_8 T5_5 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_6 : run_root_6_8 T5_6 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_7 : run_root_6_8 T5_7 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_8 : run_root_6_8 T5_8 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_9 : run_root_6_8 T5_9 suffix746 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_6_8_10 : run_root_6_8 T5_10 suffix746 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_10 ([0, 8618463782113438, 7136640756937710, 7576204537410842, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_6_8_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_8.l T5_11.l suffix752 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_8.l T5_11.l ([1318444358545125382] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_6_8_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_8.l T5_11.r suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_6_8_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_8.r T5_11.l suffix753 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_8.r T5_11.l ([0, 1435172970807611398, 1, 1134280892848173062, 2030153785089720326] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_6_8_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_8.r T5_11.r suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_8.r T5_11.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_6_8_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_8.l T5_11.l suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_8.l T5_11.l ([7066435662311534] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_06
