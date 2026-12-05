import MUB6Joint.FirstArithmetic.Parts.Slab06_07.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_7 : run_root_0 T4_7 suffix4074 = some suffix4091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 2868647833828563618, 13, 13, 0, 3147730677206620850, 3926166912912951978, 3039504115110517586, 4574975820557131198, 3200564006084832042, 3699768672863202082, 4545284318689192998, 3128735110154890382, 4185806121916702542, 4005995854369590598, 4607987979982294526, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4091
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix4091 = some suffix4092 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([3021427173849856746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4092
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix4092 = some suffix4094 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([1841105837607238370, 594217658941331978] ++ tail) = some tail from by
      intro tail
      rfl) suffix4094
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix4094 = some suffix4096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 2399092160875776714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4096
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix4096 = some suffix4096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4096
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix4096 := by
  have h12 : allH [] run_root_0 suffix4096 = some suffix4096 := rfl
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

theorem ok_root_1 : run_root T3_1 suffix4096 = some suffix4130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 1, 4376563806813208582, 3529154187381191038, 3564883096898266842, 4527369737329977010, 4014890753547644934, 4607523295132381822, 4608924643379836570, 4607662958694033362, 3852181396428109018, 4129808280991094466, 3623736518360384994, 0, 4608262183030941090, 4608381376107841090, 4607488839876347594, 4608749927460800770, 4607804391329539906, 4508109817174902722, 4608217103368563058, 4607795981007837170, 4391016578631206978, 4608314117456611874, 4607549304690067970, 0, 3706469367029254730, 3538475271435537322, 0, 4482841281637051622, 4607733184726772910, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4130
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix4130 = some suffix4132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3717275468638156402, 3344884015448367110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4132
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix4132 = some suffix4135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4608837828573393374, 4068608510298943526, 4608554667113165750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4135
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix4135 = some suffix4138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4087597211430101310, 3996830327190753902, 4258487705961235190] ++ tail) = some tail from by
      intro tail
      rfl) suffix4138
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix4138 = some suffix4155 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 21, 21, 4608732439725613870, 4608854104296014906, 4608554694387524246, 0, 3573386409532597946, 3654064174967440882, 4607468316002224474, 4030726183211801186, 0, 0, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4155
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix4155 = some suffix4191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 4535131132863071810, 4607285568331151394, 0, 21, 21, 21, 21, 21, 21, 4354987044303775322, 4607478169189115490, 3868598799994504362, 4291935727113635186, 17, 0, 4291937396290234826, 17, 3985692038587369586, 3134511494463719714, 0, 3887908308297427138, 3815380123568605034, 3616958690588556210, 3359752108757461578, 0, 0, 13, 3450887619652356730, 3617177758379453426, 0, 0, 4608751044260718322, 4608652914046671614, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4191
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4191 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 0, 0, 0, 3064127807612324918, 3270365403005054918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4199 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 5, 0, 5, 0, 0, 5, 5, 1160583620662917018, 5, 5, 5, 1025423078462584834, 5, 2011755810186589786, 5, 5, 1993723836729652778, 5, 1543512810913265690, 5, 0, 5, 5, 5, 5, 5, 5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4230 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3323663426178877466, 3805547993611019842, 3413735324136081794, 0, 4608713832185884754, 1, 0, 0, 2300675388000432974, 0, 5, 980334815846857170, 0, 5, 5, 350005893112265570, 7012695366138674, 2123628243545300990, 0, 0, 3689368509801832054, 0, 1, 0, 4048742123059064254, 17, 0, 3008956240976834558, 1, 2792237303222480534, 2476985561025122158, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_10.v).add v.v) T1_6 T2_7 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix4264 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([17, 4436051248876328546] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix4266 = some suffix4282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 3841577769550603778, 4138815482483967122, 4057750637563765970, 17, 3688455047359399690, 17, 0, 4111793781552751674, 4508110780886655366, 4075764967228195962, 4463074732943450606, 3715476447572141738, 3940656506333922682, 3832570218205357474, 4356978496336928774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4282
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix4282 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix4284 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_6 T2_7 T3_10 T4_9 v

theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix4286 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix4286 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_10_9_2 : run_root_10_9 T5_2 suffix4286 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_10_9_3 : run_root_10_9 T5_3 suffix4286 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix4286 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_4 ([0, 4238736079239031154] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

theorem ok_root_10_9_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.l T4_9.l T5_5.l suffix4289 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.l T4_9.l T5_5.l ([0, 4608783392930015386, 0, 4609250273045976770, 4393077017944268030, 3372188975921085026, 4609619090620503578, 3799120544503995226, 3727414793876626266, 4194425761165647494, 3474500731486309414, 0, 13, 13, 3353572044558420458, 13, 3119569581838633194, 13, 13, 3110078597484415666, 13, 13, 13, 3081592450265779982, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_10_9_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.l T4_9.l T5_5.r suffix4314 = some suffix4358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.l T4_9.l T5_5.r ([0, 0, 1, 2129556169260638206, 1, 2290494494381338622, 1, 1, 1, 2155034636204101630, 1, 1, 1, 1543753914729827998, 0, 2003481716459560414, 1, 2101835229925412798, 1245897368736518142, 1994456925044362294, 873263210698567678, 2074989554214874454, 1079624388596543486, 2588347135017070166, 1, 2498354307432975566, 1597753411969789950, 1904033088775982606, 1957315421696708574, 1, 13, 854914517805494270, 1957570508537163174, 1052321255885639678, 2452957671320170094, 1, 13, 1543459467803463678, 1052128068013494270, 1, 2605833767652322950, 2046174352472363006, 1668398976085061630, 997600941717696510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4358
  | decide +kernel

theorem ok_root_10_9_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.l T4_9.r T5_5.l suffix4358 = some suffix4432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.l T4_9.r T5_5.l ([0, 4607768001740056842, 0, 4608278772336330578, 4607530807078571598, 17, 17, 4608608106242942618, 4572028839489514926, 4607619064840660842, 3985691332301458694, 4608730795145690670, 4607486739817328422, 4609196980450920410, 4140848757528308910, 21, 4607855497178500790, 4192856439231704918, 17, 4608233945964505042, 4004293811565235862, 17, 17, 3807327298489453878, 4608031643668785570, 4283288289129820086, 17, 3706468138132544934, 4230217063146842210, 0, 4608985797190526410, 1327, 4607996837388387986, 4382007133092691222, 13, 1607, 4608405391958304162, 1607, 13, 3699847837859523378, 4608669231589025746, 4158168264052731070, 3461403348297615890, 13, 3798390467510086418, 4374552154151634722, 3460268652373699598, 4607565459530549226, 3769517635570023886, 13, 3181590833319701106, 4482018420173285122, 3581148960136952838, 13, 3451938752180562874, 13, 3788697172915858774, 13, 13, 3509992965708524474, 4607459862819133730, 3994758948312841918, 4014149833125400198, 4274395593045016574, 3424758824096582822, 3779821914297728518, 3323661264473698254, 17, 2892344508021947902, 3233589159536729942, 3459868429688246022, 3607704587839152126, 13, 3315682872315412126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4432
  | decide +kernel

theorem ok_root_10_9_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.l T4_9.r T5_5.r suffix4432 = some suffix4580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.l T4_9.r T5_5.r ([0, 0, 2613338548142682110, 1, 2684618073975910398, 1, 1323, 1623215218788708350, 2558745622025961470, 1802770122980483070, 1, 2964491594895945726, 2839441058492796926, 1, 2874652312258408446, 1, 1, 17, 1, 2289175582470623230, 1, 2405491181907795966, 1748568503498145790, 1, 1, 2721353930304712702, 1, 1848131162697650174, 2873777392926941182, 2198901837052313598, 0, 1327, 1452333227605454846, 1323, 1667864203772485630, 1331, 1317515140503851006, 1331, 1560006219051417598, 2758727524847669246, 1839994196948611070, 2838886929870540798, 1983511572436119550, 2650904948130557470, 1750185709260075006, 2866215789587005438, 1920671970344624126, 1928420453470920702, 1407094826896019454, 2297650651967463422, 1613662584306925566, 2055752498147311534, 1272259169091588094, 2252886780526985214, 1496788604263243774, 2578310861079089150, 1, 2658558184149516286, 1911286758351294462, 2497536270354894398, 1686924139717947390, 2649831901542768638, 1839439965611761662, 1551332902165512190, 0, 2612278703802966014, 1865490689718525950, 17, 2063341416158502758, 2603631792317529878, 1793595591423131646, 2675390817366965822, 2027461998102200110, 2892196179468574718, 2118100874918395902, 2891774439290781542, 2243845688879718286, 2946432420825243646, 2073231746680668158, 2936986065367318294, 2225967440833617766, 17, 1802317046797115390, 17, 17, 2414392527080652638, 1721419147327021054, 17, 1910121996968992766, 2720944967420207102, 2045911245222395902, 17, 17, 2739161233662648318, 1992034926345019390, 2801658002564710358, 2135706203529625598, 1983142093219528702, 3091220347654369278, 1, 3171722491054858238, 2857454803836899262, 2155096250359205886, 3055024209374150654, 2415856676658085854, 2333652911125311486, 1, 17, 2045440663229947902, 0, 2001041461057900542, 1, 2162384325108555774, 1550453817084280830, 1884325458585313278, 1218013637817507838, 2081582903530897406, 1433571040955957246, 2433940629423198206, 1, 2505251087660998654, 1, 13, 1, 2478501653418180606, 1767215211639685118, 1865687293452419070, 1, 17, 1, 1730930547132555262, 1141241372422111230, 1928275901523214334, 1361346338498297854, 17, 1, 1, 2325168254528946174, 1, 1433843363617259518, 2369602302181588990, 1820669339326070782, 1, 2892186941748584446, 2559830200845123502, 1, 2739446729105956862, 2235369489853521918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4580
  | decide +kernel

theorem ok_root_10_9_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.r T4_9.l T5_5.l suffix4580 = some suffix4582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.r T4_9.l T5_5.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4582
  | decide +kernel

theorem ok_root_10_9_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.r T4_9.l T5_5.r suffix4582 = some suffix4605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.r T4_9.l T5_5.r ([0, 0, 13, 954503642535022286, 2147148303465327514, 953958430176440318, 13, 1210777812368657950, 13, 1624968240455405342, 13, 13, 935614143986855934, 13, 13, 755391216902914046, 13, 899800739112984206, 13, 1696572835229437846, 1650841948592840142, 727815388409454590, 863239778906644142] ++ tail) = some tail from by
      intro tail
      rfl) suffix4605
  | decide +kernel

theorem ok_root_10_9_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.r T4_9.r T5_5.l suffix4605 = some suffix4630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.l T3_10.r T4_9.r T5_5.l ([0, 0, 13, 3290240174371833954, 4500767292475114722, 3717132160339310874, 13, 3564467170030270434, 13, 13, 3600575131709819346, 13, 13, 3370187863356717626, 13, 13, 3473533159331429438, 13, 3199570046275451530, 13, 3433625285330992238, 13, 2622889392400997422, 2964331732779457926, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4630
  | decide +kernel

theorem ok_root_10_9_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.r T4_9.r T5_5.r suffix4630 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.l T3_10.r T4_9.r T5_5.r ([0, 0, 1315, 1218787315689816062, 1315, 1497210524377096190, 2398905679515282186, 1192213657253396462, 2623294011745164390, 1497526655378096126, 2624050476351933566, 1723471502330564606, 2830547555449961966, 1902903467294556158, 13, 1849756795315982006, 2848817040971562030, 1966252396622823422, 2128205916656373070, 1173496172815523838, 2280290389946531694, 1433984126414340094, 13, 1151364601518391278, 2406918919722573046, 1416250696050507774, 13, 1651176362447081470, 2632195658021543462, 1821653878990741502, 13, 13, 1857954856677384190, 1335625793123516414, 0, 2640082475610537422, 1775774432065617862, 2720743224040750406, 2036618533369929438, 2757558356867546246, 1848077981734403902, 5, 3081799327421562814, 2082423350314500094, 3027260037367070358, 2253138357430959918, 3118267757695434182, 2163698846062632926, 3126642402496871822, 2334361222700097238, 2450825639628897854, 1676554374177791998, 5, 1919340087766679438, 5, 1730852338643500910, 2829456959621562358, 1983203335401496574, 2829004785355587310, 2144845086439874558, 2865934237486087702, 2037448428719226878, 5, 2199041900030197726, 1866479146310090678, 2155482600506383510, 1255070563148234718, 2515198909807066574, 1866901023767805702, 2641633865637101030, 2020339632678748158, 2938378859046371150, 2335125842842648430, 2569804970156211358, 2038608911836602086, 2830670700274539950, 2344440621885431542, 1884395809940299534, 1209093909670174718, 2225992348196667358, 1658952778178715646, 1929915591447543086, 1114966368391749606, 2190561419315871366, 1605331391321472950, 2398114030732582422, 1830801309120790526, 2622801430326107990, 2118609781634260990, 1858104287498280638, 2551157252844658142, 2091930827695677430] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_10_9_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.l T4_9.l T5_5.l suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.l T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_10_9_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.l T4_9.l T5_5.r suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.l T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_10_9_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.l T4_9.r T5_5.l suffix4722 = some suffix4723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.l T4_9.r T5_5.l ([3325468525961424230] ++ tail) = some tail from by
      intro tail
      rfl) suffix4723
  | decide +kernel

theorem ok_root_10_9_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.l T4_9.r T5_5.r suffix4723 = some suffix4729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.l T4_9.r T5_5.r ([0, 3082925056417427110, 3280670022861799406, 2713410627945291662, 2965110186336026534, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4729
  | decide +kernel

theorem ok_root_10_9_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.r T4_9.l T5_5.l suffix4729 = some suffix4729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.r T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4729
  | decide +kernel

theorem ok_root_10_9_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.r T4_9.l T5_5.r suffix4729 = some suffix4730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.r T4_9.l T5_5.r ([2596659442597252302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4730
  | decide +kernel

theorem ok_root_10_9_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.r T4_9.r T5_5.l suffix4730 = some suffix4731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.l T2_7.r T3_10.r T4_9.r T5_5.l ([3001701934000196614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4731
  | decide +kernel

theorem ok_root_10_9_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.r T4_9.r T5_5.r suffix4731 = some suffix4742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.l T2_7.r T3_10.r T4_9.r T5_5.r ([0, 13, 2497826540204679038, 3082810706680331894, 2650597461385903934, 2470919291859516974, 2992958616659778902, 2668840300616040158, 2812322050708045406, 2470171666692980734, 2434380321420435174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4742
  | decide +kernel

theorem ok_root_10_9_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.l T4_9.l T5_5.l suffix4742 = some suffix4743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.l T4_9.l T5_5.l ([2397111277293711014] ++ tail) = some tail from by
      intro tail
      rfl) suffix4743
  | decide +kernel

theorem ok_root_10_9_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.l T4_9.l T5_5.r suffix4743 = some suffix4744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.l T4_9.l T5_5.r ([1730657980596981758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4744
  | decide +kernel

theorem ok_root_10_9_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.l T4_9.r T5_5.l suffix4744 = some suffix4745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.l T4_9.r T5_5.l ([2657348215865958398] ++ tail) = some tail from by
      intro tail
      rfl) suffix4745
  | decide +kernel

theorem ok_root_10_9_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.l T4_9.r T5_5.r suffix4745 = some suffix4754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.l T4_9.r T5_5.r ([0, 2144158731014770686, 1847421965883056126, 1307381934618722302, 17, 1685231488858718206, 2343287991758389246, 2531968936933023742, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4754
  | decide +kernel

theorem ok_root_10_9_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.r T4_9.l T5_5.l suffix4754 = some suffix4754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.r T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4754
  | decide +kernel

theorem ok_root_10_9_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.r T4_9.l T5_5.r suffix4754 = some suffix4755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.r T4_9.l T5_5.r ([1578274181336038966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4755
  | decide +kernel

theorem ok_root_10_9_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.r T4_9.r T5_5.l suffix4755 = some suffix4756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.l T3_10.r T4_9.r T5_5.l ([2352295182867955118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4756
  | decide +kernel

theorem ok_root_10_9_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.r T4_9.r T5_5.r suffix4756 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.l T3_10.r T4_9.r T5_5.r ([0, 1640796810127310758, 1069121707601231870, 1982468201203572734, 1487490545956495358, 925436995440713726, 1379825946407731166, 13, 1659330280751079422, 2397295993931030430, 1947156328333606910, 13, 1875450182837805038] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_10_9_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.l T4_9.l T5_5.l suffix4769 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.l T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_10_9_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.l T4_9.l T5_5.r suffix4769 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.l T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_10_9_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.l T4_9.r T5_5.l suffix4769 = some suffix4770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.l T4_9.r T5_5.l ([2865591191077817942] ++ tail) = some tail from by
      intro tail
      rfl) suffix4770
  | decide +kernel

theorem ok_root_10_9_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.l T4_9.r T5_5.r suffix4770 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.l T4_9.r T5_5.r ([2676413618071961470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_10_9_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.r T4_9.l T5_5.l suffix4771 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.r T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_10_9_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.r T4_9.l T5_5.r suffix4771 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.r T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_10_9_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.r T4_9.r T5_5.l suffix4771 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_6.r T2_7.r T3_10.r T4_9.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_10_9_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.r T4_9.r T5_5.r suffix4771 = some suffix4772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_6.r T2_7.r T3_10.r T4_9.r T5_5.r ([2451849363189882358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4772
  | decide +kernel

theorem ok_root_10_9_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_5.v) T1_6 T2_7 T3_10 T4_9 T5_5 suffix4288 = some suffix4772 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_7 T3_10 T4_9 T5_5 suffix4289 = some suffix4772
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4742)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4722)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4580)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4358)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4314)
            · exact ok_root_10_9_5_b0
            · exact ok_root_10_9_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4432)
            · exact ok_root_10_9_5_b2
            · exact ok_root_10_9_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4605)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4582)
            · exact ok_root_10_9_5_b4
            · exact ok_root_10_9_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4630)
            · exact ok_root_10_9_5_b6
            · exact ok_root_10_9_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4729)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4722)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4722)
            · exact ok_root_10_9_5_b8
            · exact ok_root_10_9_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4723)
            · exact ok_root_10_9_5_b10
            · exact ok_root_10_9_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4730)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4729)
            · exact ok_root_10_9_5_b12
            · exact ok_root_10_9_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4731)
            · exact ok_root_10_9_5_b14
            · exact ok_root_10_9_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4769)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4754)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4744)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4743)
            · exact ok_root_10_9_5_b16
            · exact ok_root_10_9_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4745)
            · exact ok_root_10_9_5_b18
            · exact ok_root_10_9_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4755)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4754)
            · exact ok_root_10_9_5_b20
            · exact ok_root_10_9_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4756)
            · exact ok_root_10_9_5_b22
            · exact ok_root_10_9_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4771)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4769)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4769)
            · exact ok_root_10_9_5_b24
            · exact ok_root_10_9_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4770)
            · exact ok_root_10_9_5_b26
            · exact ok_root_10_9_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4771)
            · exact ok_root_10_9_5_b28
            · exact ok_root_10_9_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4771)
            · exact ok_root_10_9_5_b30
            · exact ok_root_10_9_5_b31

theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix4772 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_6 ([0, 682736704488173566, 0, 1, 1569189485834919830, 1, 116034121477316606, 0, 826895553890148350, 1470444305049542462, 728220565579325438, 1488766334886624958, 1471024241673887742, 9, 1462298173723197382, 1948212416902282878, 736445188129030142, 1235922667077132286, 21, 1150705787073396734, 1, 1, 1263805332954210302, 1659752904388296702, 2353588644527808086, 1442186531194822654, 1024120843933794302, 2055664536794070854] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix4800 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix4800 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix4800 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix4800 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix4800 = some suffix4800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4800
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix4286 = some suffix4800 := by
  have h12 : allH [] run_root_10_9 suffix4800 = some suffix4800 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

theorem ok_root_10_10 : run_root_10 T4_10 suffix4800 = some suffix4845 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([4607266168568691034, 0, 3643417378013372006, 3413735909482310694, 0, 3680026502038027430, 3878777960210980342, 3387643708898541198, 0, 2856378243710156502, 2271451659894415030, 5, 2280819258444922406, 3073074032581189318, 2550991216967097974, 3073451963933507126, 2569269292108856846, 2549781454083063702, 2036833204685406206, 5, 2856487508055531518, 2388474224482983934, 2811899837706788678, 2370776133034459134, 3761600807216627510, 3109138074101595902, 3406665259890892038, 3001614340940406326, 3073435252215241990, 17, 2468039620143161342, 2819512857438003150, 2198632324512112638, 3161988799227379710, 2847080155975270398, 2919722347100642838, 2676607131468783494, 3018375434069516286, 0, 2316505471692291670, 2209034506499227054, 2596572592482860254, 1991150919541841918, 1676703336964710398, 2370635266965520382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4845
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix4845 = some suffix4846 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([3832569691142208870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4846
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4264 = some suffix4846 := by
  have h12 : allH [] run_root_10 suffix4846 = some suffix4846 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix4846 = some suffix4967 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 4192858806715187814, 779131393919468454, 0, 0, 21, 8319629791077538, 21, 21, 0, 8153084120613838, 7594643425773242, 7382803069126202, 8762018461314246, 0, 8504218961762178, 8583117272639066, 0, 21, 8188031958804210, 8609746060793882, 8495688700233114, 8478436126549234, 99077433727248122, 243192905635157690, 8249466605471402, 8214578837390906, 17, 8847635599923138, 21, 8020605489792602, 8547718034704346, 8530297986615242, 7840354084292418, 21, 8249028879100042, 756601914288859202, 0, 17, 5, 5, 414328196571482570, 612486614891354682, 189148619105393394, 0, 8029886418962242, 8539900866263202, 8046881696835850, 423336417968781786, 0, 21, 21, 8098963003148434, 21, 324255633435306298, 21, 0, 0, 8303236427936750, 5, 8048020428608962, 611802473740376034, 7717574520554986, 8363593838032898, 7585624183129882, 8064697929144538, 826818578719185242, 1589302331151751266, 173590366308539682, 1569288595032775202, 1381759031445559682, 0, 7786874035906826, 7303775511144434, 7611226617375090, 549435572448557802, 7286123073751386, 680553716143258862, 8310035151461354, 0, 0, 494767044805270654, 0, 1867551291995347874, 2542713004184820330, 0, 2254825675250088738, 1588565608524193214, 5, 2002395714264440374, 2173848842262682998, 2812928980858346606, 2443801013786451550, 1426005013951135214, 5, 2182284295454490230, 2650878559269477518, 1767662859736087926, 0, 503739101191601638, 1462421233126555166, 899635016743140630, 1760041120751844622, 2371919479047880086, 2516289556252867838, 988804152450612974, 2011068345259458014, 8160876904397338, 0, 2587634872914607574, 2921050658662047126, 2010417434401251102, 2497122853497241078, 0, 2227523666398567694, 2632891501657734262, 2723183267681598494, 1515356104291254214, 2272127589315075910, 1705634790032542522] ++ tail) = some tail from by
      intro tail
      rfl) suffix4967
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_7.v) T1_6 T2_7 L3 L4 L5 suffix0 = some suffix4967 := by
  have h12 : allH [] run_root suffix4967 = some suffix4967 := rfl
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


end MUB6Joint.Seed0Native.Slab06_07
