import MUB6Joint.FirstArithmetic.Parts.Slab03_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_7.v).add v.v) T1_3 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([4610575906827034870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([9, 4006930494030808482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix3 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3126889514870502498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix4 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix5 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3491255675185526306] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix6 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 0, 9, 9, 3289671282017842274, 3172674457319216394, 3361403695492117326, 9, 5, 9, 9, 5, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix23 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 9, 9, 0, 9, 9, 2703790163195197706, 9, 3253475599749780382, 9, 3019411418399544850, 2875436942042093226, 9, 9, 2622602267549948258, 9, 2469690891962538442, 9, 3064333340342399814, 9, 2839267476254496290, 3001414809645159222, 9, 2749300959513859754, 0, 2775716095120634970, 2649588840108389530, 2451676708470781050, 0, 9, 0, 2722332069588047794, 9, 2379574953309706826, 9, 2181636411901315794, 9, 2650230495085115330, 9, 2551248034536265826, 9, 0, 5, 1686328585712826154, 21, 6476573036218578, 7855965670796382, 7320130315512442, 6572943403313778, 4757040505141466, 1495905279194009926, 2650220714613702662, 5267057842667030, 1450166246580640394, 2071662480630101578, 1171065981606862846, 1981590744668769186] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix81 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 9, 0, 6327022350563514, 114026309260145046, 2307894864390381574, 6239369777040330, 0, 1040339715535026338, 4529591036795242, 4775383467039386, 0, 1774426197350037010, 2341879664851866230, 1161936734103508450, 1963577287894462822, 932252770905872338, 1657331984994227266, 0, 5619519560277494, 0, 1333073502226303346, 662037252044880506, 17, 607993747371031442, 0, 17, 17, 1558253191780628394, 2170742445220140138, 1486195275636865338, 2035634001124021994, 0, 1603288633508326526, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_7.v).add T3_8.v).add v.v) T1_3 T2_7 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix118 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 500022702073043042, 13, 21, 21, 166641894639536730, 21, 0, 1423145881648182658, 2161736014756213118, 1297344554238698730, 2044766050758004742, 382814737261114626, 1567401721988927494, 509821549775385810, 1487119892270690310, 1315059250064500650, 887473007883659226, 4740491614115810, 869202587360727854, 5809293981607922, 5374129057501782, 0, 1, 1, 2072533792424603654, 1821040530623913990] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_8.v).add T4_6.v).add v.v) T1_3 T2_7 T3_8 T4_6 v

theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix145 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_0 ([4474603761986445530] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix146 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix146 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_8 ([6345639842089818] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix147 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([0, 113293675864017546, 770124313216870674, 1197965882537290298, 987088760663894090, 1158084808881277218, 112985812566800858, 517922690128256038, 501082630577154258, 870311828795337218, 797145670496258706, 1215980109356911418, 788824824085572138, 986780897508289242, 4969360966916954, 382814289493327166, 5638216038763202, 320626384129403898] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_8_6_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.l T4_6.l T5_10.l suffix166 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.l T4_6.l T5_10.l ([1666340106747709162] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_8_6_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.l T4_6.l T5_10.r suffix167 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.l T4_6.l T5_10.r ([2314858152735093778] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_8_6_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.l T4_6.r T5_10.l suffix168 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.l T4_6.r T5_10.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_8_6_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.l T4_6.r T5_10.r suffix169 = some suffix170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.l T4_6.r T5_10.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix170
  | decide +kernel

theorem ok_root_8_6_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.r T4_6.l T5_10.l suffix170 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.r T4_6.l T5_10.l ([0, 13, 13, 13, 1954790934812951550, 13, 13, 13, 13, 1468402175476212922, 13, 17, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_8_6_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.r T4_6.l T5_10.r suffix185 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.r T4_6.l T5_10.r ([2323865944586126038] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_8_6_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.r T4_6.r T5_10.l suffix186 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_8.r T4_6.r T5_10.l ([0, 13, 17, 13, 13, 17, 17, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_8_6_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.r T4_6.r T5_10.r suffix195 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_8.r T4_6.r T5_10.r ([2819261405061531026] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_8_6_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.l T4_6.l T5_10.l suffix196 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.l T4_6.l T5_10.l ([0, 5, 1131107191876588746, 1585636502932828910, 1441662051816674698, 1918603807918707638, 5, 5, 1085376098397820562, 17, 17, 17, 743577721848755786, 1261016690250183786, 1103549032395978578, 1783433851569206778, 5, 5, 21, 770555339215467570, 635623271432574890, 1261016603688564114] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_8_6_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.l T4_6.l T5_10.r suffix218 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.l T4_6.l T5_10.r ([0, 2080759783320146030, 1, 2458973890139238926, 2972436740976324614, 5, 5, 5, 17, 17, 1918541875245175502, 2485995196592181398, 17, 2846282702623167198, 5, 5, 1387117462821810470, 2189179721889583110, 2080671169303319478, 2783232282028765526] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_8_6_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.l T4_6.r T5_10.l suffix238 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.l T4_6.r T5_10.l ([0, 17, 17, 17, 2116699888048068586] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_8_6_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.l T4_6.r T5_10.r suffix243 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.l T4_6.r T5_10.r ([0, 17, 17, 17, 2774224888644613682, 3377706758045062226] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_6_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.r T4_6.l T5_10.l suffix249 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.r T4_6.l T5_10.l ([0, 13, 1450968318661956350, 1343049052894135634, 1766026778246173622, 13, 13, 13, 13, 1190150966137303774, 1559300999619031958, 1190502809732166358, 1541686823241151366, 645035091645179418, 1104006429677626490, 987097556824303346, 1477479743047468394, 13, 13, 13, 1415009890285970762, 21, 645096664296731746, 582217792647808818, 1059128762424284522, 13, 645567255138886762, 645707992048223954, 1050706503246071122] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_8_6_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.r T4_6.l T5_10.r suffix278 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.r T4_6.l T5_10.r ([0, 1910097986352050366, 1, 2279094088356876654, 2819701519001317382, 1, 2189505880774439318, 1, 1667334614772265054, 1, 2099425091866087662, 2676122720474075142, 1613682845223702670, 2027846884746580270, 2586407089768419334, 1621550951186928182, 2252063411853742086, 2107693196723094438, 2756211165333868990, 1523034709178483310, 2099380975068651526, 1955028429441835862, 2684198153031196710, 1162676370220093886, 1919403772077166598, 0, 1730376213252681998, 2135488953375477766, 2216333964140491014, 2729480224297938950, 1523540483873378662, 1865580959214399518, 1928560984842424694, 2387593869663956998, 5, 5, 5, 5, 1289810699726770462, 1640915480190898182, 1667910757875593494, 2127049058382745606, 1549862792678543926, 2044766170740273294, 2188758084153143998, 2774225477558334118, 1298144998594658966, 1703108325453918526, 1775033977651974870, 2377918193654362406, 1199193349747634622, 1676192237471068166, 1766061962132681142, 2522305656283721894, 978930384369832502, 1352430086455136446, 1397422101685056094, 1973377078824546398, 0, 1, 1, 3134882883319697414, 1, 1, 1, 2810949371715547142, 1, 5, 5, 5, 5, 1, 1, 2568374995700494342, 1, 2603159344400084998, 3026681937758670854, 3233592223089209934, 3670441034899394990, 2198249043341201414, 1, 2972383998786089198, 3490297517997961310, 2270666855867215878, 2721131907981332486, 3188723536797519878, 3643753662489735174, 1883713795918213126, 1, 2657818110974365702, 3180314270138560518, 1095689723616158238, 1757718551230173190, 0, 1388678785639952806, 1685722847117447302, 1739739653989372350, 2126763349029212270, 13, 1577856358352421054, 13, 1964928431543144638, 1163912220316512614, 1451984266877825078, 1497046650977677678, 1866113122079150086, 1105523754843353486, 1362096992283725950, 1389153774000648614, 1722244224632860774, 1131859258005807822, 1478346158419837350, 1523333775787680534, 2009282731094041014, 13, 1352553232041968110, 1379566033352459054, 1793558549657043462, 844112666609848966, 1163639541877281094, 1181671532069565110, 1640678054398628134, 772266178787525294, 1060311837111665046, 1069371812471595758, 1451905102040338846, 0, 1, 2559038226827579398, 1, 1, 2370129055253139462, 1, 1, 1, 2316419878954135558, 1, 1, 2136487128915570694, 1, 1892391451316125742, 1, 2621332398699302918, 3152853336343953414, 1703605304726118566, 1, 2306590675387138158, 2846978220843900934, 1577777090629120006, 1, 2243918237231632390, 2793370036330541062, 1379891488928829494, 1, 1938029919027269638, 2505456551396954118] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_8_6_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.r T4_6.r T5_10.l suffix434 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_8.r T4_6.r T5_10.l ([0, 1712168300067038754, 2216078877324842130, 13, 2126543446359237722, 2810765133619275114, 2108511455047742594, 2036959636333089874, 1414640453867440154, 2035635627842397914, 17, 13, 1892065994984646242, 2702168543753324594, 1086379057663187138, 1711640534242907938, 2882311978057234946, 1104943212057454586, 1622395374422263458, 2720851349547641122] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_8_6_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.r T4_6.r T5_10.r suffix454 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_8.r T4_6.r T5_10.r ([0, 2810254763649938102, 3413736727413887174, 17, 2720613977044349510, 3396030492589641734, 3571363159974474622, 21, 2837584421467238806, 3459273997340561414, 3895622040161244110, 4580168531248599446, 2676132133930922446, 3342699539490811910, 3743238687676691294, 4607788546411622638, 2666139034760054178, 3233592180013384746, 17, 17, 2603089275497653410, 3341679047702438662, 3359693342427801346, 21, 0, 17, 17, 17, 17, 2513589131338699150, 3134610796546174982, 17, 17, 5, 5, 2244054850222412046, 2811274946272030806, 2964441210300658318, 3518128491499352550, 17, 17, 17, 17, 2549045993802068910, 3134513309973336998, 17, 17, 2756527728424383422, 3481290115521663734, 17, 17, 2171412316216611494, 3044687907823546790, 3323963636963079410, 4075765068141032522, 0, 17, 4201865841722691654, 3571512187446538246, 3913934816151089158, 17, 21, 5, 5, 3297584086188437510, 3644431166921732102, 4049385722581348662, 4544710892159234166, 17, 17, 17, 3589376412969104230, 4021721582219018990, 17, 21, 4003707131466117782, 4508109817528398326, 17, 17, 3832570981113606350, 4454067120107229254, 4544138837139026934, 4607531816079135778, 3571361918657681426, 4228886820499428930, 0, 2225807355972768222, 2765817098893045838, 2918904301226635806, 3670442386065789070, 2045993224399622670, 2505030532987130030, 2640138521242030670, 3315168291994497198, 1965209905467650430, 2496326712417947654, 9, 3288682825745690886, 1803352997858021822, 2253449077829775422, 9, 3081768360841572358, 2144293962338292614, 2873305192952123974, 3071463447002723530, 3607391098662495418, 1883604153438847902, 2504555544433279542, 2711659553936524362, 3517319707251098510, 1757771643963790102, 2522745863973695734, 2846943463281259462, 3877739351395791574, 1533022671253672774, 2127058017507963294, 2352281978364417006, 3490861453173191078, 0, 3252135043437916166, 3617014101906378758, 4129808955666509950, 21, 3000267870416703494, 3378613764473671686, 3904945917030584326, 21, 2973646193734389766, 3360981686337187846, 3869453234384924742, 4301798296394788870, 2730724655940251654, 3127040976681840646, 3599567367878545414, 4004890806379507718, 3449765327006618158, 3958671599744270790, 4030728969957262466, 21, 3305650774535573646, 3913636114546458702, 4039736602902979454, 21, 3369122960139653126, 3968162583469944838, 4589175382862500470, 4607628907958825782, 2910301465102217222, 3536283534219309062, 4607296051353620614, 4607778836484207126, 3949665038170699594, 4607453415095649650] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_6_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.l T4_6.l T5_10.l suffix607 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.l T4_6.l T5_10.l ([1684354273303546034] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_8_6_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.l T4_6.l T5_10.r suffix608 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.l T4_6.l T5_10.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_8_6_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.l T4_6.r T5_10.l suffix609 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.l T4_6.r T5_10.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_8_6_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.l T4_6.r T5_10.r suffix610 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.l T4_6.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_8_6_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.r T4_6.l T5_10.l suffix610 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.r T4_6.l T5_10.l ([1423146250796255458] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_8_6_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.r T4_6.l T5_10.r suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.r T4_6.l T5_10.r ([2278829630534518394] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_8_6_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.r T4_6.r T5_10.l suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_8.r T4_6.r T5_10.l ([1873505869801458170] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_8_6_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.r T4_6.r T5_10.r suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_8.r T4_6.r T5_10.r ([2729189180719515770] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_8_6_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.l T4_6.l T5_10.l suffix614 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.l T4_6.l T5_10.l ([0, 17, 17, 229929870160693322, 1067361554328880818, 842181684134398354, 17, 21, 1058353822431581946, 17, 21, 4547544561981058, 4864014000790170, 1013317988988967090, 17, 4968949828372874, 1, 725087024929549282] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_6_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.l T4_6.l T5_10.r suffix632 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.l T4_6.l T5_10.r ([0, 17, 1783433508659537202, 9, 17, 17, 1783433023362233642, 2368900674570507022, 17, 1094382920488318042, 1909534032462737878, 1900526561832081098, 2612094830828991698, 752108820988086170, 9, 1729389192282819018, 2476986223913764874] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_6_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.l T4_6.r T5_10.l suffix649 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.l T4_6.r T5_10.l ([0, 17, 17, 1, 1963576826910452434, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_8_6_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.l T4_6.r T5_10.r suffix655 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.l T4_6.r T5_10.r ([0, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_8_6_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.r T4_6.l T5_10.l suffix661 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.r T4_6.l T5_10.l ([0, 21, 644472142287210098, 554593663249156362, 1139419440189302738, 13, 600104648940136042, 13, 1041105568474933122, 21, 5550213006485154, 5730497832061338, 0, 21, 779879198078240058, 662847179897661282, 1315059782581577346, 21, 573272167016817978, 465308920817600250, 933054361698346546, 21, 303161742130738402, 78175274078984026, 635790397384594986, 21, 21, 21, 402399263212889602, 21, 266046628851501050, 4846603133250394, 17, 21, 86725078177220490, 5853652444834274, 374168204095531442, 21, 21, 21, 4749476567296842, 21, 21, 21, 5994132034210194, 21, 6179176447403666, 6258417973078274, 0, 13, 456556808637867314, 366634349277513386, 744470525272991234, 13, 13, 13, 13, 21, 21, 21, 294770269001237978, 13, 13, 13, 250033339898471858, 21, 6179245602432826, 6381392122022154, 212896236315453650, 13, 13, 13, 159372010107430970, 21, 21, 21, 6574699817429178, 21, 21, 21, 6917790327719986, 13845049668364610, 5048930276289522, 869203153728211658, 545692017797376666, 21, 21, 5206598651939802, 21, 21, 6134783832312586] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_8_6_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.r T4_6.l T5_10.r suffix752 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_8.r T4_6.l T5_10.r ([0, 1270023812752884834, 2035635363068543566, 1963577588041950818, 2630109920768885954, 1104111983330116746, 1738767687483793830, 1648493384196859346, 2504009749824234446, 410284962012607454, 1225093249957703686, 0, 1288117453262251014, 2017620895579505590, 17, 17, 987123945942082626, 1468454952558527222, 1531241464144225562, 2341879896712201442, 770951163510240118, 1360201435504423270, 1567261120878138594, 1792689514926307414, 537410495606293470, 978292668422423126, 867, 867, 1224987370187794242, 17, 17, 17, 545419339489003202, 1288037980029478402, 1468181612458715354, 2305850528952567842, 58731512554243730, 1306051914465076690, 1567260155331463586, 1558251448808250122, 5800919235323522, 383316141334144274, 867, 867, 0, 2576066811370586966, 3053448015498576574, 17, 17, 2116700302406705678, 2720182197308408198, 2918340155194975378, 3404728519918806042, 2215779193310245078, 2918340207066722334, 3179548452228027410, 3733490742722597750, 1540688468407136278, 2324393272697413638, 867, 3458771741096030718, 17, 9, 17, 17, 2071663739632756114, 9, 2873303652521306010, 3341677670229157658, 2188756844462687546, 2846281917712966802, 3125504604388018122, 3625403785194809122, 1297071430376391654, 2242879420012618606, 867, 3332670239147116170, 357125773542868050, 942334240906461374, 0, 807468143883969634, 1207879492671259470, 1216781138432222490, 1828575796791788502, 13, 1059687315336831870, 1050662523552056594, 1541057903973295110, 411723122336220178, 771676841234350814, 867, 867, 348954202470843434, 654943890627363622, 867, 867, 374981842767193746, 824774457932064178, 761512956664490066, 1711376104290797482, 285367246863877730, 663247403433387434, 591145828661733322, 1162368508098733850, 6390197098972778, 204038570990675266, 867, 867, 6733235994150482, 132499946189210962, 867, 867, 0, 1684812452768170454, 2314911677627686918, 2585074388498236286, 3197563426828501782, 1460177828948705862, 1955221944599257230, 2188960524201550454, 2954369678486659502, 1199158166322716966, 1847495857980317702, 867, 871, 1023983973617402310, 1487617189478981638, 871, 871, 1468296434844034234, 9, 2513016215158974242, 3107490902148966050, 1122143974884566178, 1792933702575432670, 2053649770770237042, 2837275465974220282, 680843987977757630, 1576848658054152926, 867, 871, 510424083307717666, 996386233147597398, 871, 871, 932253566240966514, 17, 9, 1243002223920834970, 2314858205241640890, 5233065008195522, 914775025559930186, 0, 17, 9, 17, 17, 410328488123435522, 1315305224404150594, 17, 17, 194014504665369314, 1333187144647887290, 1540237785206091190, 17, 5879474672896450, 527650347357186386, 230060640466599510, 1630362760855547014, 17, 21, 9, 735061117013204942, 1711989980115050078, 0, 9, 9, 17, 9, 9, 17, 9, 1468726219336222842, 9, 2567058199917349666, 3224583333188233770, 9, 6231481342732274, 321210760000234898, 0, 5660105275054450, 761846684850272490, 617485154629762070, 1648509813724486434, 6223029114722522, 275902531518535818, 5576671424117658, 1122090494185577154, 6468872682531090, 5897307729086666, 5984916094245934, 788867625484278790, 6820767745820834, 6477883825596498, 6600779684051666, 14895668133206922, 21, 186234197177326466, 6133878964191022, 1050519919374097934, 21, 6591803839503050, 6723465826811190, 528656980223466878, 0, 9, 2422961351418493530, 9, 9, 1973041605649103370, 9, 834220560280070178, 9, 1892011421203290842, 2693554891045919218, 267246875337144258, 9, 1262053398074104442, 2171612821509994914, 9, 1874409966618942734, 9, 9, 1352463447496924366, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_8_6_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.r T4_6.r T5_10.l suffix987 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_8.r T4_6.r T5_10.l ([0, 1058530628223642306, 1918541608394238314, 17, 1032309474882070986, 1621559746691492138, 2558052875194026818, 338456064425659494, 0, 17, 17, 17, 870135907664504994, 1630311747504662522, 1, 17, 455831128964168258, 1747404821372770578, 17, 249549553847462106, 897122320369588242, 1, 2386915872858397726, 1, 17, 1, 17, 1, 1, 1756410823437594206, 1, 1, 31709458126131198, 1, 2666138376417635750, 483411279476837058, 0, 681587255711893490, 1225814725403920218, 1244031433255881226, 2188758014862019010, 13, 1050750483987269354, 13, 1748205893404559578, 168950953690130450, 604357230702022654, 1, 1478174632152402626, 169223632699426690, 547121381253801698, 9, 1141288667892410690, 1, 653347400279346182, 1, 2107692329154440830, 13, 501153000510843522, 1, 1270155830872047510, 1, 6126133130792014, 1, 1, 7181517979339322, 6759529087298218, 1, 582806555092590590, 2485995494323515254, 17, 1261016673244020014, 1, 959274299537985446, 1, 1, 239517301988139006, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_6_10_b31_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.l suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_8_6_10_b31_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.r suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_8_6_10_b31_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.l suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_8_6_10_b31_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.r suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_8_6_10_b31_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.l suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.l ([2476988013928753130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_8_6_10_b31_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.r suffix1070 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.r ([3233592145954760322] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_8_6_10_b31_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.l suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_8_6_10_b31_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.r suffix1072 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_8_6_10_b31_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.l T5_10.r.l suffix1073 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.l T5_10.r.l ([0, 17, 17, 17, 17, 17, 17, 17, 2819260627094337506, 3440756834866091818, 17, 17, 867, 867, 3431749918072535546, 3985692097258555610, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 867, 867, 3386712926363487870, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_8_6_10_b31_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.l T5_10.r.r suffix1103 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.l T5_10.r.r ([0, 17, 17, 17, 17, 17, 17, 3904627184403162770, 4336972370866488826, 17, 17, 867, 4255907912606360882, 4409030033061701658, 4607372825599813514, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 867, 4111792140980332786, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_6_10_b31_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.r T5_10.r.l suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.r T5_10.r.l ([3413735176434928514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_8_6_10_b31_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.r T5_10.r.r suffix1133 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.l T4_6.r.r T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_6_10_b31_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.l T5_10.r.l suffix1134 = some suffix1167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.l T5_10.r.l ([0, 2017621281400530578, 867, 3044441012473899218, 17, 875, 2476988400694035778, 2756211370685851738, 3463275683556321226, 867, 867, 867, 867, 867, 867, 875, 875, 1936555750123211458, 2765217424446294458, 17, 17, 1207167009491368610, 2368901297422240162, 2666138567277583614, 3404728219072514938, 867, 867, 867, 867, 867, 867, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1167
  | decide +kernel

theorem ok_root_8_6_10_b31_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.l T5_10.r.r suffix1167 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.l T5_10.r.r ([0, 3377707050630112746, 3850584590723007874, 17, 17, 3206570793146311946, 3787534599742039218, 3958671093004191578, 4382009020049721074, 867, 871, 879, 4607452230904694570, 871, 871, 875, 871, 3323663323007322378, 3760512126152140930, 17, 17, 3125505386280560858, 3679447668042729546, 3886612941190138522, 4282929347705440762, 867, 871, 879, 4607302066624998066, 871, 871, 875, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_8_6_10_b31_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.r T5_10.r.l suffix1200 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.r T5_10.r.l ([0, 17, 17, 3733491514473278058, 17, 17, 4336973115921484910, 4607302885286906522, 17, 3995175168541879358, 4607487972317915802, 9, 4607892111644306250, 17, 17, 17, 17, 1, 17, 1, 3527213057016156158, 4607390215618768790, 1, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_8_6_10_b31_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.r T5_10.r.r suffix1224 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.l T2_7.r.r T3_8.r.r T4_6.r.r T5_10.r.r ([0, 17, 21, 17, 21, 21, 21, 4607548884328548730, 4607750988577982666, 17, 21, 4607725029384481114, 4607909481368684714, 4607953452824382026, 21, 17, 17, 17, 21, 17, 17, 17, 17, 17, 4607627581608799462, 4607803409131096954, 17, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_8_6_10_b31_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.l suffix1252 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_6_10_b31_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.r suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_6_10_b31_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.l suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_6_10_b31_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.r suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.l T4_6.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_6_10_b31_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.l suffix1253 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.l ([2359894063317117770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_8_6_10_b31_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.r suffix1254 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_8_6_10_b31_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.l suffix1255 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_8_6_10_b31_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.r suffix1255 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_7.r.l T3_8.r.r T4_6.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_07
