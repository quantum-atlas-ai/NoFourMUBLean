import MUB6Joint.FirstArithmetic.Parts.Slab02_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_9.v).add v.v) T1_2 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 1796933180114264422, 1210525077102354438, 0, 0, 0, 0, 0, 0, 0, 5, 3746643912429672026, 3056697870796199018] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix14 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 2778338347458463034, 3093810223230518230, 0, 2121191155023536390, 1562121399494434822, 2435431457287250934, 1958279008100532230, 2643468368751124486, 1, 2642896107120435822, 0, 890150203869437958, 1208314385015039162, 0, 2660919301261026834, 17, 0, 1931819947687232086, 1183968319672942598, 2417399466327639170, 1832353839713611782, 2562464632575688790, 2030328634411778054, 2615733771582800758, 2264523928220332038, 2633589840132822122, 0, 6125386042607978, 148627280895450074, 1873505705179974902, 6829141273188450, 0, 0, 0, 0, 0, 3262675560299501834, 3181680886764542338, 1750030509574811654, 2784846292923193098, 2919742814700968138] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix56 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2074999296531582982, 13, 0, 2408115190415758046, 2507401090295050630, 2543399100757766742, 0, 0, 0, 2309357614371418118, 1702368388194175570, 0, 0, 3242599042918132682, 3044440771142298546, 3026426651415710682, 0, 0, 17, 17, 17, 2577654537148517002, 0, 3915054413286217890] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix81 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([13, 3055384491250333058, 17, 0, 4057748841018997346, 17, 3868597845731789434, 17, 4609250772978244682, 3209254546328220606, 0, 0, 17, 3431749695153105770, 3967676994659543754, 4463072407823756250, 17, 3733490818303355890, 3233591517791095578, 21, 17, 21, 17, 21, 0, 0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix109 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3209351303292777342, 3923009768674817714, 0, 4562678592751048858, 13, 0, 3825447250460742994, 4607477292224370570, 0, 13, 4391014642784127354, 21, 21, 0, 0, 0, 4610257353897272634, 4060683513558659078, 3646035569084084230, 3673277670250594310] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix130 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3353158627861680942, 3011519607500574726, 1, 3745112747797090310, 3690726289866634402, 3547412035555356678, 3619189060594216966, 4177449301459448006, 3600575132716246754, 4204613794123838054, 4078979438005166790, 4276293285397114886, 0, 4267558928334983174, 0, 4589663254257176582, 4170339652789322118] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix147 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 1, 2883854521589411846, 0, 2866253273306353670, 2920867647995801606, 0, 0, 1, 1, 3209906110356725766, 3425402902048452614, 3597073000608191298, 0, 9, 4276504717660827974, 4393747867323420950, 9, 9, 0, 0, 0, 4276249768712638470, 4420417750584979462, 3970005217079161406, 4186221953888137694, 0, 4258174097888973254, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_7.v).add v.v) T1_2 T2_9 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_7.v).add T4_0.v).add v.v) T1_2 T2_9 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix178 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([0, 0, 4303736038678426690, 0, 4611391697965597134, 3476775045040538486, 4358592716056043526, 3855077655167348822, 0, 3501955340611413986, 4528749693142361426, 3628003843245009242, 0, 3872731998893991810, 2904818574843975650, 3030146276836862706, 2382260890138319658, 4611427952323384378, 3165710935222392362, 3656410491456068170, 2624795684036942210, 0, 4609630421516388450, 0, 4610882956591059470, 3246336199106762002, 3520647237833070714, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_9 : run_root_7_0 T5_9 suffix206 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix206 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([0, 2531136624490705462, 2126270123894370446] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_7_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.l suffix210 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.l ([2991906479197147142] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.r suffix211 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.r ([3136663545525637126] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_7_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.l suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.l ([2821349956717416454] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_7_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.r suffix213 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.r ([2938953436780179462] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_7_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.l suffix214 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.l ([3090560021474308302] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_7_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.r suffix215 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.r ([3271780814789047198] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_7_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.l suffix216 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.l ([2524183681551142918] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_7_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.r suffix217 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.r ([3128651064420106246] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_7_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.l suffix218 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.l ([0, 3126644770277945406, 3054108153718239958, 13, 2946329600319287710, 2964229139147518326, 17, 17, 2711799226391589598, 3198267425996746758, 3053633242948169926] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_7_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.r suffix229 = some suffix292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.r ([0, 3370322643054850054, 3396777403060581038, 3370112021470114014, 3888729274604941550, 3342575247407706710, 3297912922121957582, 3798445060471648366, 3216263720493642742, 3662669314843997314, 0, 3180243702601741134, 3491290929023677174, 3207370853624836678, 3635568802013376902, 2946012721612584114, 3243549192022389914, 2910089520760222710, 3306757933710177166, 3044968510921896918, 3342487303384724382, 3036049255585280758, 3432699956291433054, 2801739126787798314, 3072227576853296418, 2729760723486897290, 3081366700432553034, 3405282938227519950, 1, 3815739072907554822, 3162018378273518430, 3509094436048990942, 3198135183626727974, 3707402379147079958, 17, 3599042931773665742, 3324121302448468262, 3779345152347164678, 3017727199844234214, 3333260425155310470, 3008781599203390182, 3459466750867796486, 0, 4266617677662908582, 3581745490691028154, 3780220447744709510, 3907050771865457842, 3725675523481793390, 4014169550655320494, 4609461973254164950, 3432897858842391866, 3726220700105340362, 3617800392840049690, 4041964920222905562, 4410574836686819334, 4140305473812951046, 3761489073902973742, 4176061969129795822, 4609356763835675030, 3460104819916132358, 3508549332217360862, 3473021805495390214, 3987236318063636486] ++ tail) = some tail from by
      intro tail
      rfl) suffix292
  | decide +kernel

theorem ok_root_7_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.l suffix292 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.l ([0, 1, 1, 13, 2793563472195956742, 1, 2865479715186003974, 1, 2162325059740365446, 1792823986941157382, 2001211177580490758, 1, 2820114376826630150, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_7_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.r suffix306 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.r ([0, 1, 1, 1, 1, 0, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 3108591119328342542, 3753146670515220662, 3117849119104667654, 3627687734400094214, 1, 1, 1, 1, 1, 1, 1, 3628223892406071302, 2794891034204454918, 3228049712957726726, 3145344465715769350, 3537895731999674374, 2884742369149808646, 3245794809317343238, 0, 3252547596203323598, 3734999700436979718, 1, 3546419970687774726, 2865176725782786774, 3442125424539201982, 487, 487, 3027156388628394414, 3617562891009388606, 2982348996753633286, 483, 2612755137273263022, 487, 487, 483, 1, 1, 1, 1, 3279296820102033470, 3698891979249700870, 1, 3501401772976259078, 3315377883274063878, 3617791452651032582, 1, 1, 3008843232311243078, 611, 2892145337931780102, 487, 0, 4204173904684896262, 4610341617301069998, 4015638112585228294, 4611084436998504454, 4204165554157326662, 4430303536570336006, 4232224593528201222, 4611577193349095918, 4221941652156665862, 4610244340976935206, 4006568877301047302, 4611171711287500934, 491, 4610455682271007550, 483, 4467566807411794702, 1, 1, 1, 4186142171854811142, 4610377076714209430, 3988695903230885894, 4584177459285958662, 3978782543354716166, 4420899888282755078, 3844263584131694598, 4286411685437874182, 611, 4610235884370444518, 611, 4611295183300272198, 0, 1, 1, 1, 1, 487, 487, 1, 1, 2757788831308853254, 3227138760242626566, 1, 1, 487, 483, 1479417655112474630, 927528242668503046, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2631661894308315142, 487, 1, 1, 0, 1, 1, 1, 17, 3926995167560032262, 3819049071584195478, 3265106511655580222, 3809223639305994246, 4134300101760766358, 3611865151366213638, 3566846678013604670, 483, 3521811024318330098, 2832760497106261010, 3066947488339809770, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3746340636954955782, 3963163737045012998, 1, 3427235441902965678, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3270131012830154758, 3590646933065199622, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 3960706795674705926, 4393852168669700102, 3817268581005910022, 4259451901035462662, 1, 1, 1, 3263998848340090886] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_7_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.l suffix507 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.l ([0, 2891846925940683890, 13, 2657255039550092674, 13, 2342284592347608218, 13, 13, 17, 2711175288078455630, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_7_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.r suffix518 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.r ([0, 3180648815723828474, 3117910845451694966, 3298845813197854018, 2685846678890763962, 3044969020987012570, 3289020388313954066, 0, 2702800925340202506, 2973315840851572274, 2594811377264620954, 2946452658619143578, 13, 9, 13, 2514340208036124610, 2549511343782753906, 2792987039337805474, 2396459402598020642, 2703038243649091138, 2288302762678548410, 2504765686551664674, 2036162885079529410, 2297776111452330058, 2909773011626226914, 3234331122699596978, 2873805899028231174, 3342540770736337774, 13, 2919105751441921682, 13, 2865273782404953634, 2747467434721015130, 3044977521171887418, 2666437911838192810, 3072078352585061442, 2477216487153071818, 2738706611223656186, 2279075850429134474, 2630673185653126818, 0, 9, 3154343408050828898, 9, 9, 3072671701519947530, 9, 3081969094534878914, 3298871394023200658, 9, 2595756419847665866, 9, 3554600970962670818, 3789139969536840614, 3934055009371608258, 9, 3109272442153154258, 9, 3459704227129980218, 3708092201494533602, 3734648078926345174, 4059918063908541658, 3018501185980847970, 9, 3009815035531237178, 3262825253926029290, 2711957881027704834, 0, 13, 9, 13, 1955770837788834266, 9, 13, 13, 2414553171264141490, 13, 2153538061541775634, 13, 0, 9, 9, 9, 2496633470918449514, 9, 9, 3770339613881380870, 4140746784323408310, 13, 3451907035898332850, 3368700635271525458, 3977301894069277906, 0, 3125734705018696598, 3526845205137322750, 3188811625687675438, 3815154900862496942, 13, 3234041152168523018, 13, 3405213448697541502, 17, 3314964800777221038, 2954413227456328446, 3490631660641186262, 2675146181239084482, 3008649936104322458, 2558052754299745570, 3044643797918020730, 3517319329429303342, 3860366532009267206, 3544499298739680086, 13, 4003761345760587854, 3598462870712480246, 3188556324979675598, 3778800353101508614, 17, 3269621211822240802, 2792239780790457370, 3440758186925945446, 0, 4482492028251975686, 3509450840227861858, 3753041104421065786, 3934072842075465018, 3815259882546787110, 4418909324147945502, 4609277925491143094, 3481932289045165442, 3662950901212468802, 3788423461617865762, 4041860011351082330, 4608426108586881110, 4175991747349073926, 3886939605236183910, 4607665221098295326, 4609207900377457230, 3107492148413069082, 3351776534887217194, 0, 13, 13, 13, 2666323905207072674, 13, 2495125984643078042, 13, 13, 13, 13, 2900326308233721450, 13, 2873305045602538946, 13, 13, 0, 9, 3037206279655131034, 9, 2928315063267284994, 9, 2892642585324722210, 3190776705088858274, 9, 2361516922227165794, 9, 3680948639543158114, 3414141122178258530, 3581789600004396802, 3671163200804803978, 3978801164071708274, 2820123342432172282, 9, 2730469344691292562, 3082725747511683514] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_7_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.l suffix694 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.l ([0, 13, 1641311209686200326, 13, 1748091208946676542, 438401672548938134, 13, 6627476317104082, 13, 13, 2333031730685513902, 1568699411962699782, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_7_0_11_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l ([2983427825911664742] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_7_0_11_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r ([3389744741568119630] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_7_0_11_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l suffix711 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l ([2255049357254918150] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_7_0_11_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r ([3021913925107392902] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_7_0_11_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_7_0_11_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r ([2804294493864445850] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_7_0_11_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_7_0_11_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_7_0_11_b15_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l suffix715 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l ([0, 2432796285992957162, 487, 487, 487, 13, 2307491387604875218, 1334191385531496250, 1408782254600738306, 2144337108704163258, 487, 487, 487, 1612895129419380722, 491, 707812805813672074, 487, 2819833278570164886, 611, 487, 487, 13, 2695628673726780806, 13, 615, 2522340479408796566, 611, 487, 487, 1918761827110483498, 611, 615, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_7_0_11_b15_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r suffix748 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r ([0, 3226902302081299922, 3484310584167065282, 487, 3891045782393579050, 2650485684861470826, 2480228439603398898, 2940294212385016226, 491, 3475311828818167682, 487, 3566847594067330994, 491, 2777122383266785762, 491, 2679551188840721330, 4321312324753543430, 4583615323368202974, 4268574800426622982, 4413524724027523774, 3190961758049863266, 3493485132527028034, 3426833364715554162, 3611884496494540594, 491, 4610552851778224982, 491, 4170329773573002214, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_7_0_11_b15_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l suffix780 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l ([0, 1406649202837918118, 487, 268522676579811334, 1715869536618410854, 537841502524626842, 630055205359774010, 7374980595574834, 648516870995392890, 487, 487, 6987481428043002, 819652679306729026, 6214084943808866, 487, 21, 8811772664560554, 2316586696255045638, 487, 1, 1, 13, 1742892735523918718, 7859248244282310, 1652546532055979618, 487, 487, 1191451411403620766, 2039547507780113246, 195163312414385714, 487, 7339342746859354, 1192879976991430738] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_7_0_11_b15_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r suffix813 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r ([0, 3012905721127847170, 17, 17, 2094171894810696122, 17, 17, 487, 2886803957366732850, 2067149045276800994, 17, 487, 2274314858562730778, 1409588752950500114, 3647913063644361094, 3602876603312772210, 1, 17, 2706661204759287482, 3021912611706017714, 2337145755879348098, 487, 3328156635729434010, 2607361098776581498, 2877655978902296210, 487, 2697626724333525210, 2012692854291306674, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_7_0_11_b15_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l suffix842 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l ([0, 1911368151622277578, 1362518515703646978, 13, 1487730874105740002, 13, 457110564706585950, 13, 13, 13, 615, 13, 615, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_7_0_11_b15_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r suffix857 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r ([0, 1930727875621571418, 1956852297668168490, 9, 1309345484843527582, 2003598360939040150, 2551521074196375882, 9, 2282567396031023778, 2886805402644167426, 615, 2687200173408332482, 615, 2454459503929040006, 1767815715930467414, 9, 917985672659894270, 1769912823972036494] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_7_0_11_b15_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l suffix875 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l ([0, 8356017835601446, 21, 7796702695419406, 21, 13, 13, 8258644529446214, 21, 737902322549529474, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_7_0_11_b15_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r suffix886 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r ([0, 684545289067159350, 17, 17, 1940917669872016058, 17, 615, 2157019267709541194, 1589231644294781666, 17, 1071379885856923118, 1751590057082363134] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_7_0_11_b15_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l suffix898 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l ([3289557900622143494] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_7_0_11_b15_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r ([4024770109827227654] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_0_11_b15_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l ([2777193875525574662] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_0_11_b15_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r ([3435945964970766342] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_7_0_11_b15_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l suffix902 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_7_0_11_b15_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r ([3809121390050047370] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_7_0_11_b15_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_7_0_11_b15_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r ([2633838986518337282] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_7_0_11_b15_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l suffix906 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l ([0, 3260974945001156614, 3707785130076762118, 3027574680374530054, 3492447599647268870, 13, 3626277305383964894, 13, 3353004291632463878, 2963376644233859326, 611, 2756835404361789446, 611, 2332873056742847522, 611, 1864771718849180350, 611, 1, 1, 1, 1, 13, 3779676066624061446, 13, 3528626299991392262, 3224761078738636806, 3590475667125215238, 1, 3433645383662723078, 2729189627020128910, 615, 2549283429597028358, 615] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_7_0_11_b15_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r suffix939 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r ([0, 4240212030673993734, 4610465295492915422, 4033925619977256966, 4611463154856849470, 4411525548709732742, 4610883538246001558, 4512561318611562502, 4053237097845503058, 611, 4610297775024775430, 611, 4611541766288961654, 611, 615, 611, 4611495155152073378, 1, 1, 4420453133669261318, 4610637068556829078, 4196482075148546054, 5, 3996683039641247750, 21, 3853403103211905030, 4322687172941115398, 615, 4610430025824764342, 615, 4043868830697525998] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_7_0_11_b15_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l suffix970 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l ([0, 1, 1, 1, 1, 13, 2814053616313176350, 13, 1, 2460516622111367174, 3056310311005044742, 1, 1, 1023702499935756702, 615, 1151182880367064274, 1940187106928236066, 1, 1, 13, 1, 1, 1, 1, 1, 1, 2154377766291923182, 2795339250818732526, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_7_0_11_b15_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r suffix1000 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r ([0, 1, 1, 1, 1, 3111624369047082122, 3273920634505139666, 2679146614718731762, 17, 3683615917134057574, 3656805068524491590, 1, 1, 615, 2985540493212915410, 2399782520217409282, 2661122982058923890, 1, 1, 1, 1, 1, 1, 1, 1, 3057132281576559650, 3201519796004853058, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_7_0_11_b15_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l suffix1029 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l ([0, 13, 13, 13, 615, 13, 615, 13, 13, 13, 13, 13, 615, 13, 615, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_7_0_11_b15_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r suffix1046 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r ([0, 3101057239161497498, 3466696888925227066, 2967571928442738690, 3301136371824998546, 13, 13, 615, 3916929840888760222, 615, 3449756412773893606, 1993022369045425214, 2561328357137738782, 1507948183957806494, 2255940713113984126, 4447854065725096758, 4611253335012922642, 5, 5, 13, 13, 615, 4611112288681031114, 615, 3183479463539119954, 2533472569349970882, 3273446974334114714, 2416792525521483530, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_7_0_11_b15_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l suffix1075 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l ([0, 13, 13, 13, 615, 13, 1453728201195919714, 13, 13, 13, 13, 1984753095896209202, 1921952925991573474, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_7_0_11_b15_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r suffix1090 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r ([0, 2417885582878316642, 5, 5, 615, 2480996940645407066, 1994362054047177034, 2309736915408001346, 1652044982216825746, 2102606877010434850, 1688055886855019234, 17, 5, 5, 2444537470646228906, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.r suffix708 = some suffix1112 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.r suffix709 = some suffix1112
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix898)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix711)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix710)
            · exact ok_root_7_0_11_b15_b0
            · exact ok_root_7_0_11_b15_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix712)
            · exact ok_root_7_0_11_b15_b2
            · exact ok_root_7_0_11_b15_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
            · exact ok_root_7_0_11_b15_b4
            · exact ok_root_7_0_11_b15_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
            · exact ok_root_7_0_11_b15_b6
            · exact ok_root_7_0_11_b15_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix748)
            · exact ok_root_7_0_11_b15_b8
            · exact ok_root_7_0_11_b15_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix813)
            · exact ok_root_7_0_11_b15_b10
            · exact ok_root_7_0_11_b15_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix875)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix857)
            · exact ok_root_7_0_11_b15_b12
            · exact ok_root_7_0_11_b15_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix886)
            · exact ok_root_7_0_11_b15_b14
            · exact ok_root_7_0_11_b15_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix902)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_7_0_11_b15_b16
            · exact ok_root_7_0_11_b15_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix901)
            · exact ok_root_7_0_11_b15_b18
            · exact ok_root_7_0_11_b15_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_7_0_11_b15_b20
            · exact ok_root_7_0_11_b15_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
            · exact ok_root_7_0_11_b15_b22
            · exact ok_root_7_0_11_b15_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix939)
            · exact ok_root_7_0_11_b15_b24
            · exact ok_root_7_0_11_b15_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1000)
            · exact ok_root_7_0_11_b15_b26
            · exact ok_root_7_0_11_b15_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1046)
            · exact ok_root_7_0_11_b15_b28
            · exact ok_root_7_0_11_b15_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1090)
            · exact ok_root_7_0_11_b15_b30
            · exact ok_root_7_0_11_b15_b31

theorem ok_root_7_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.l suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.r suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.l suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.r suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.l suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_7_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.r suffix1112 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_09
