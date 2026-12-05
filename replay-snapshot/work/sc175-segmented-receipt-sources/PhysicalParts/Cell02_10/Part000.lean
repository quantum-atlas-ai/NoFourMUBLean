import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_10.v).add v.v) T1_2 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([5, 3307271236576353310, 0, 0, 3145133703991139002] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3463274636719381838, 0, 0, 3787534410418776482, 4598183395713499430, 0, 2224785777851099250, 0, 0, 1351088546216495346, 1190067284354276202, 2675146174261790730, 2535570569606125406, 1738397709483125730, 0, 607994315475372818, 5163142796459222, 1621303548050803330, 1148425943776168998, 1288037549647350886, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix27 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2197763716548234398, 0, 0, 0, 5312684202141634, 788138308242762074, 40681928301226898, 0, 5453009230924218, 6011312004147802, 21, 481893430552660642, 310756619001465666, 4934168356809658, 5118714620545962, 5373783836867042, 5835346741684818, 21, 0, 0, 0, 5642030506298354, 5747411991653258, 6240268061363042, 6398159691131882, 6618285438626546] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix54 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3619329253499214570, 17, 0, 2531084561969013486, 0, 0, 0, 4113686423796899022, 4337463428999626206, 3851656864064347158, 3314654290472341086, 3492277635815459842, 3459877227596147966, 4220194432038739718, 3996180061567851574, 3451261454564318494, 3671824693695880390, 0, 0, 3325829167426554634, 3307128674034846554, 2902147754939632466, 0, 0, 2846280491690585550, 3179547636907490662, 2522021850903292982, 2855288729891040310, 2792237279133060678, 3206569286311697870, 2828267200929991806, 3670440150976568258, 2900324640308160794, 3062454510184704498, 2693158499220450502, 2864295680037858406, 17, 0, 2386913424137989702, 2675144289714277798, 9, 2504007718513724678, 2531027843716804358, 2918338334710517278, 2260812557329657190, 2648122743464668406, 2476985545500724782, 2323863450102214030, 2180098469809803062, 2630107361785220870, 1927545562411093694, 2395920700668653014, 2630108319252205054, 2395919820686823302, 2882309572151758462, 9, 2567057993205427526, 2386913578773368446, 2215777076275465702, 1972968071423471502, 2513013788762378094, 1648339960654516022, 2251805538463182390, 0, 2900324614562442550, 17, 3215576511202188686, 2936353540354976950, 3170541012943387790, 2720180328945978758, 17, 17, 2954367251938135574, 3206569311955852670, 2720180380426947910, 2972382303030914270, 3251605377015856622, 5, 2936353609132981502, 3233591510847462606, 2693158765583322574, 2522022151441468774, 2765216745983708414, 2927345714387148398, 3251605394195758542, 2666137236505070990, 2990396770310012198, 0, 2089676252375116830, 2449964634637872134, 17, 1774423797649526110, 2224784292660038878, 17, 2341878295196003398, 9, 2044640342017191214, 1891518238053960782, 0, 17, 17, 2549043817833106582, 17, 17, 2693159375200332854, 17, 2467979084728601814, 2783231316224773270, 2305849669875067942, 17, 3634621850967391026, 3644184122424826610, 0, 2864295199537659638, 2485993251552865694, 2404927415011028958, 2080668778501869214, 0, 3314655857798708822, 2936353695107587406, 2909331376099245774, 3305648684288663078, 2603086901935148518, 2999404064120905070, 2936353051281620798, 2549043783799791166, 3035432981474139590, 0, 1837474802208443782, 0, 2648123473474456686, 2359892762466569494, 2756209812999986390, 2161734567765601374, 2558051532408081470, 2738195534816468246, 0, 3589375434833747206, 3044440111603608450, 3441583737379232814, 3143519621454879758, 0, 3233765075695323858, 2622031775221984242, 2053646807286483578, 0, 2314856894816586002, 17, 0, 0, 21, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add v.v) T1_2 T2_10 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix209 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix209 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([1634180417860934202, 2120411062397311354] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix211 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 0, 8397522827733218, 1080860370032151210, 2426927124926438002] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix216 = some suffix233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([3344943798948993794, 3098484375329982562, 0, 2945820347798323398, 3062755599803965446, 2693161302429836450, 13, 0, 2388776223408267270, 2577795431935705094, 1892853245788667990, 2378991162325024774, 2496643080978587654, 2631619059785523206, 1759089818122149894, 1877178617023244706, 2867552720700910194] ++ tail) = some tail from by
      intro tail
      rfl) suffix233
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix233 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 3826071773733624650, 4086673622042507898, 3978650362167958106, 4042701952391669562, 3335153025828678402, 0, 13, 3869361746066743094, 13, 3898015018000845594, 3018731171964677534, 13, 4014325756883861110, 2821030185155750982, 3968546491186020230, 13, 4024353302221036234, 13, 13, 2982763947722509782, 3082986630841977578, 0, 4049498433516477894, 3950101410326437886, 4321027927464197414, 3833695310534679758, 4231168668739836538, 3968247904950353918, 3806506724433599750, 4564424617657277750, 4140868218191354642, 4336368312940824086, 4484186656689715818, 4096727573294226170, 4384597344411195794, 3636904899481966874, 4448698820263966106, 3889854180537407162, 3461526494337067746, 5, 0, 2803147728125316150, 3869806258143895222, 4195815543670200922, 13, 2955821514937847294, 13, 3074137761378871986, 3000989452740787742, 3128392063257012842, 0, 5, 3979152039522343338, 3734474561429708462, 5, 4267407485784038394, 3897849974972488266, 5, 5, 3934326355264543410, 5, 3353677597616203978, 4268361896052136226, 0, 3798418724994685850, 5, 2918340974879540118, 0, 0, 13, 3217804349021284722, 13, 2848852227037096394] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add T4_5.v).add v.v) T1_2 T2_10 T3_4 T4_5 v

theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.l suffix308 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.l ([0, 3463738712810704030, 4147821170412191054, 2972381131185523226, 3431749456525101770, 3601006141248923234, 4609286036211275634, 3771844040848642054, 4608723902553916214, 3414454203808287830, 4004172372767677582, 2801508305621526882, 3526325229306198682, 3619469140644930818, 4609734877540292162, 4609419180466122950] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.r suffix324 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.l T5_0.r ([0, 3905225963515943898, 3787534548334852946, 3734502654076787490, 3805813001416612578, 4095947464404637658, 4347841846077035866] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.l suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.l ([3922641851033157662] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.r suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.l T4_5.r T5_0.r ([4102786608591610914] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.l ([4024741605928935430] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.l T5_0.r ([4610290139032826046] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.r suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_4.r T4_5.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_4_5_0_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l ([2712297281538919550] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_4_5_0_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r ([3643416951575748350] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_4_5_0_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l ([2459128141443591294] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_4_5_0_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r ([4607794726242567302] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_4_5_0_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l ([2857753872983173322] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_4_5_0_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r ([4131806374689958418] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_4_5_0_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l ([2740457972826257002] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_4_5_0_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r ([4608334843617437346] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_4_5_0_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l ([2316371940218440782] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_4_5_0_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r ([2900964680939622022] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_4_5_0_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l ([2036599007910538382] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_4_5_0_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r suffix348 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r ([0, 291, 291, 291, 291, 1439, 1439, 1439, 291, 607, 607, 607, 291, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_4_5_0_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_4_5_0_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r suffix382 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r ([4298861772869207950] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_4_5_0_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l suffix383 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l ([2263120392630630602] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_4_5_0_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r suffix384 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r ([0, 1992482202674330282, 1439, 1439, 1439, 1439, 13, 607, 1439, 607, 13, 1439, 291, 291, 291, 291, 13, 4609346754140267714, 1958357758763816002, 1439, 13, 291, 291, 291, 13, 4487872219785344422, 1624673572146206354, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_4_5_0_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.l ([2586332831523327086] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_4_5_0_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r suffix413 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.l.r ([3688496911411068782] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_4_5_0_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l suffix414 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.l ([0, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_4_5_0_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r suffix419 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.l.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_4_5_0_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l suffix448 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.l ([2767901782853519418] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_4_5_0_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r suffix449 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.l.r ([4249286993278691642] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_4_5_0_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l suffix450 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.l ([2524681015036933378] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_4_5_0_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r suffix451 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.l.r ([0, 4608361206646024098, 291, 291, 291, 291, 291, 291, 291, 4609623535749431642, 4609426271608959778, 4456132026233602054, 291, 291, 291, 291, 291, 291, 291, 291, 4348704981811740678, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_4_5_0_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.l ([2154339110740200526] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_4_5_0_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r suffix476 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.l.r ([0, 291, 291, 291, 291, 13, 2747245009887662078, 291, 291, 13, 2044639530595332014, 291, 291, 13, 13, 291, 291, 291, 291, 291, 291, 13, 291, 291, 291, 13, 291, 291, 291, 13, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_4_5_0_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.l ([1748509369364647046] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_4_5_0_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r suffix510 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.l.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_4_5_0_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_4_5_0_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r suffix544 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.l.r ([0, 13, 3289246216589045078, 291, 291, 13, 13, 3454071803942069522, 13, 13, 291, 13, 13, 3298218231635070366, 291, 291, 13, 13, 3418227793663075418, 13, 291, 291, 13, 13, 3781651503771203054] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_5_0_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.l ([2029161910518282290] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_4_5_0_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r suffix570 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.l.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.l.r ([0, 291, 291, 291, 291, 2039484124682155274, 291, 291, 291, 291, 291, 291, 291, 13, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.l suffix336 = some suffix603 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.l suffix337 = some suffix603
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_4_5_0_b8_b0
            · exact ok_root_4_5_0_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_4_5_0_b8_b2
            · exact ok_root_4_5_0_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_4_5_0_b8_b4
            · exact ok_root_4_5_0_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_4_5_0_b8_b6
            · exact ok_root_4_5_0_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_4_5_0_b8_b8
            · exact ok_root_4_5_0_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_4_5_0_b8_b10
            · exact ok_root_4_5_0_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_4_5_0_b8_b12
            · exact ok_root_4_5_0_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_4_5_0_b8_b14
            · exact ok_root_4_5_0_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
            · exact ok_root_4_5_0_b8_b16
            · exact ok_root_4_5_0_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_4_5_0_b8_b18
            · exact ok_root_4_5_0_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_4_5_0_b8_b20
            · exact ok_root_4_5_0_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
            · exact ok_root_4_5_0_b8_b22
            · exact ok_root_4_5_0_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_4_5_0_b8_b24
            · exact ok_root_4_5_0_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_4_5_0_b8_b26
            · exact ok_root_4_5_0_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_4_5_0_b8_b28
            · exact ok_root_4_5_0_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_4_5_0_b8_b30
            · exact ok_root_4_5_0_b8_b31

theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.r suffix603 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.l T4_5.l T5_0.r ([0, 4021720672693722654, 3851129982831041614, 3463274731083136078, 3778527271736990798, 4608767461750340218, 0, 1439, 291, 3589374185300565830, 3913634358862405198, 0, 607, 607, 291, 1439, 607, 1439, 1439, 1439, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3463274713852828918, 4608616240624926038, 4518449350296214498, 0, 1439, 1439, 607, 607, 607, 607, 1439, 1439, 291, 1439, 291, 291, 1439, 1439, 291, 607, 291, 291, 1439, 4609171385621432142, 1439, 607, 0, 607, 607, 21, 3824037475538443566, 3698377108607736730, 4607853056187954418, 3715837628344441802, 0, 21, 3951137376524311138, 3923843237432793714, 3806855560846907858, 21, 3807084224847026522, 3879141389514054194, 3789087358385658274, 291, 3761889924727445946, 4556220983790277962, 21, 3960566813862926666, 0, 3842805309017954674, 291, 291, 291, 291, 291, 4609277201468589154, 291, 21, 291, 291, 291, 291, 291, 291, 291, 4177233031188190794, 291, 291, 4050331355530139730, 4514155200310680690, 3778904790919028110, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3553346869700885806, 0, 4085901502109981806, 3896918345093487258, 291, 3860647767311391434, 4610601583292929754, 4609668060462589494, 4411516526360794898, 3698269009243488254, 3986624604406815902, 291, 4609250224438856054, 13, 4610104956324886538, 4169845077396219690, 4609619737345083394, 3950881603076496398, 3833929557337971314, 291, 291, 4610654497373738626, 4294545943979628370, 4609958207384786270, 4321488540115408610, 3653206805196562430, 3878626294547618878, 291, 291, 4323160978806359978, 4610113898538907594, 4269214540301452906, 4609918701738649478, 4185543875382745802, 0, 291, 291, 291, 291, 291, 4447431193230579330, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 3779539358541945378, 291, 21, 1439, 291, 3788449762202622538, 291, 3761243519591651954, 4321031310882641794, 291, 21, 291, 3734710173432813970, 291, 291, 4095895524786312994, 291, 21, 291, 3752508934687037986, 291, 291, 291, 4077731558411212690, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.l suffix845 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.l ([0, 2116697253525441058, 4093778276032754242, 2440957667337021770, 2451805874235109934, 4282981858820632582, 3026812947687403526, 1621493992693873734, 0, 1828467328034082262, 291, 17, 1439, 1439, 1439, 1439, 1439, 1531229336217415310, 607, 17, 17, 1439, 607, 1179948101636402750, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1432150127420938874, 2116698013306391210, 1920574142432458402, 0, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 291, 291, 1439, 291, 1439, 1439, 1439, 291, 291, 1439, 291, 1439, 1439, 1426304554864997690, 1439, 1677046395858580578, 2315251748811305838, 1756594070184978834, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2251806663527082170, 2083126749113086006, 3811458788165402630, 2586590722193874950, 1225511631638961090, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1792438934818007674, 1488633241551238474, 0, 291, 291, 291, 291, 291, 291, 1, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1317233693772739382, 1802690669383250206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_4_5_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1004 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l ([3089476228224379642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_4_5_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1005 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r ([3395721372097018690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_4_5_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1006 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_4_5_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_4_5_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1007 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 1439, 291, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_4_5_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1013 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_4_5_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1013 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l ([3769520789668037470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_4_5_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1014 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_4_5_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1014 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l ([0, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 607, 607, 1439, 1439, 607, 607, 1439, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_4_5_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r ([3143519354991201266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_4_5_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l ([2567058431024138978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_4_5_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_4_5_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1049 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l ([0, 1439, 1439, 1439, 1439, 1439, 607, 607, 1439, 1439, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 291, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_4_5_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1079 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r ([0, 607, 1439, 1439, 1439, 607, 1439, 1439, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_4_5_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1090 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l ([0, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_4_5_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1106 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r ([0, 1439, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_4_5_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1111 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.l ([4143327866384384582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_4_5_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1112 = some suffix1113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.l T5_0.r.r ([3517318811194063674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1113
  | decide +kernel

theorem ok_root_4_5_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1113 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.l ([2765217415873161618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
