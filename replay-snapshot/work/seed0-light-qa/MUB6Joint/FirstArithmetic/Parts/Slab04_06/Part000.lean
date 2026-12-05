import MUB6Joint.FirstArithmetic.Parts.Slab04_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_6.v).add v.v) T1_4 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 2333823378218349086, 1334969840166482806, 0, 0, 4094988742117793798, 0, 0, 13, 2334345870678577158, 1, 2803317408715874310, 3787535075796050854, 4301156139505758214, 4607242533991866534, 0, 3413736071180428246, 3653164503307866118, 3724484213989638542, 3473736979055063046, 3958671152983098962, 4607540208805983250, 4264915670197970186, 4607997167841702638, 1, 3509995109476470790, 1, 1, 4481088924271518914, 4608252863770178318, 4607470879828616062, 4608635107579982310, 3135408859120234502, 1, 1, 4391015532287758718, 3922641995925480318, 4463433324051689478, 1, 1, 4032545199412506630, 4059944411120615430, 3887892557584388102, 0, 1921271536400781318, 2507055288708173830, 2309850262904238142, 3591446440087384438, 0, 3055974576010817878, 3074314078043238510, 2741764191684637166, 4194769150867927910, 4150084655019700870, 3398766369376547814, 3182594489365475334, 5, 3074692661936615430, 2841204100392022214, 4411478562981278206, 5, 4366758874204598534, 3538707811070153454, 2785723414768136198, 3726447532801257806, 1, 5, 3843963447012184070, 3565834961917292998, 1, 1, 3817304003804991494, 3916576134685593606, 3854329658627411974, 3681579452425949190, 1, 0, 1, 1, 4608059866444267606, 0, 3923046771464806406, 3442668869355048966, 1, 3483517689189740550, 4607294434502394774, 4608432183864283646, 4607751470704870102, 4608810098246299982, 1, 4607892740332823190, 4608995399786713334, 1, 4609311758730997838, 1, 4228886470262047182, 4238860049842860038, 1, 4122184093619695622, 1, 4402260705712881670, 1, 1, 1, 1, 0, 2984577024266555398, 2841265716344926214, 1, 3165331255385862302, 0, 3128585731673296902, 2759778590370075134, 3191750364130652166, 2813795397745111566, 3925150964515549838, 3317754352843183054, 3808206907961242262, 3290759143517270974, 1, 2850228814741360806, 1, 1, 4150770750258417918, 3444149811332911838, 3997745120202486054, 3399113815251997398, 1, 2597481904240324734, 1, 1, 3735718340161695902, 5, 3654855822740861126, 3164526412924859014, 1, 1, 3299889488183783766, 1, 1, 3574705822174302830, 4204840334602367070, 3583625060733448902, 3997754895296000006, 3971378951107514374, 1, 3980298069483130966, 3825966941579202566, 3664540320638169206, 1, 3664522728569286950, 0, 4607365103206548554, 4608252657796182918, 4609004972505194990, 4607944735015137654, 0, 4609241208541795070, 5, 4609769429062250910, 4610582148196168078, 5, 4465311288569319430, 0, 4607927580931572630, 4608713984830292710, 21, 4609039088319603310, 21, 21, 4609294848765002110, 4609514463579341070, 21, 4608414909539283230, 4608740047296073926, 4608243333917184870, 4608520110350668526, 1, 1, 21, 0, 4609548668473127558, 3943578778960507902, 4411557316431975086, 3826476392815735834, 4609240942479963250, 4159478882073081090, 4528360635480912922, 3988368484771992834, 4609936185881801030, 4358279380233359870, 4610076640204247278, 4178065026746487374, 4609610764648584038, 4538097909735248774, 21, 4303884341193479078, 4609188106488926406, 5, 4501339038304178422, 3898340473100915438, 4608933114053825318, 4591120759572034262, 4033202171191489562, 4438482904447029254, 4439097883416514574, 1, 4258936306361938086, 4609338094841524710, 4609496167010832782, 4357734023036260958, 3744991762073616390, 3583222626030305286, 1, 3826442861921779718, 4375328368987234310, 4474917269829447686, 4285405558102335494, 4492957516018274310, 3781072271010967558, 4428939525904248838, 4419730265869471750, 4609461180484038662, 1, 4114347559503134726, 0, 2967393253877346646, 3620018895344562630, 4006831483874653118, 4610560407620636838, 4285808370611614190, 4329396285691576326, 0, 3853138833074462726, 3979748855237464070, 0, 21, 4510838818331857190, 4087588414524010974, 4042342999561928710, 4267821365017587718, 4203803602595262470, 4465486540968439814, 1, 0, 3637804595695317574, 3835580349102068702, 4583529747769200646, 4141640406069924398, 4240834582568677382, 2705823355343271522, 3610681842987372926] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix253 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([4607321294213317566, 0, 4608626139545523102, 4609425746349495198, 21, 4609839806572220894, 4609188329709285974, 4609646310376665110, 0, 0, 0, 21, 4483430192306893622, 4609927449851302150, 4609284768972337622, 4294085494405927454, 4438562180877774854, 0, 3925370866605634786, 4574249852274651662, 4114337333303702494, 13, 4610041309929214126, 4474959554844127286, 3619038131173938282] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix278 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4219879560599013714, 4608128700225934626, 3979009441922168290, 4608643962616394462, 3200301458804609030] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix283 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4499391098233288370, 3914565528466748118, 3389064279712674438] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix286 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3607390320387280694] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix287 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 3689691069257096262, 3671940330116095110, 3915609320288427574, 4400498081246748102, 0, 3959128471217381374, 4013286437263777614, 3472599549142478846, 0, 5, 1, 1, 5, 9, 1, 1, 3815163135547940366, 3805549349237243798, 1, 1, 4247957110735773358, 4175416109090209790, 3897067302352330534, 1, 3459352521599664126, 3180898761343757798, 9, 3001027455132675422, 3879308264106156030, 3190134659016715902, 3859591918171004150, 4147821967929949870, 3490296782541524614, 4274880954789404670, 3599095543908454398, 0, 2774409798582292478, 2910221306645851582, 2766374313507876214, 2739449472766725598, 2261342625433808414, 3035794279091138542, 0, 3609232553422101814, 0, 2154626348064591870, 1, 1, 3735518059445026814, 3226277633445941198, 1, 3950199278500569086, 3377803171040702462, 3879306414221504510, 3387869911796248574, 0, 2541431783701008006, 1703221718491860606, 2819920263743999998, 818797520102402818, 1253673373442265086, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_7.v).add v.v) T1_4 T2_6 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix351 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix351 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_7.v).add T4_2.v).add v.v) T1_4 T2_6 T3_7 T4_2 v

theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_7_2_2 : run_root_7_2 T5_2 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_7_2_3 : run_root_7_2 T5_3 suffix353 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix354 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_4 ([0, 3262429896458115258, 0, 5, 5, 5, 5, 3689665033249233610, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3109571817484850530, 0, 5, 3352519974911481666, 1, 3217799521215976374, 3001661043106649906, 0, 5, 5, 5, 5, 5, 5, 2731621386681325130, 5, 5, 5, 5, 5, 5, 5, 4611295997799454534, 3242589615701976286, 0, 4364118651721226930, 4067839824868939690, 4085467482989533226, 3807276666057660722, 0, 3977362773804850082, 3653556101292498070, 3716976430257543434, 3644602443116845466, 5, 3289231050898676418, 4419247331061275482, 4050426506562772126, 4032729489124366418, 4005435521537939682, 3609496453879175778, 4391016503781423274, 4094235397867969346, 4608244283807037210, 4608696041800481282, 3690290111309680966, 0, 4023178045006287954, 3977786141943272618, 1, 1, 4509918897008284334, 4607269606188110150, 1, 3483616220333216898, 0, 3528194965458917042, 3397309393321072426, 5, 0, 5, 5, 5, 9, 5, 9, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 5, 9, 3335094778139251254, 3091575355144671934, 2704994793439630706, 2380445761532859914, 3880020861905802650, 3789720497214723602, 5, 3656224757960938954, 1, 3682285545607663902, 5, 2957486754795361562, 4608218369177539406, 4337343311649092598, 3460006803042129794, 1, 3334241441505443846, 2560193278876971830, 4608829731096891974, 4447349776115045722, 1, 3466524518649696262, 0, 4096535634364078634, 0, 4357877522344449194, 5, 3512058137009984510, 4610551905101050938, 3827458528169451526] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_7_2_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_2.l T5_5.l suffix498 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_2.l T5_5.l ([0, 3725355403865758626, 3473598143570909650, 3441708183070972594, 4086069958100917130, 3762259510547192170] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_7_2_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_2.l T5_5.r suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_2.l T5_5.r ([3760953633546444726] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_7_2_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_2.r T5_5.l suffix505 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_2.r T5_5.l ([0, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3432977386486897670, 3387541442715983150, 3172067409066466430, 3045632625562623382, 3163148557356112530, 3063805701714352994, 5, 2730846939250695162, 3708101471812721694, 3734745172223729014, 3415648627597515950, 3343301062843964918, 5, 3352458238212709186, 5, 2992433837474061298] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_7_2_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_2.r T5_5.r suffix535 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_2.r T5_5.r ([0, 2956246959175769702, 3287794147125108470, 1, 2883235432449973398, 2451298594632768822, 3734107940387299214, 3198693714113339382, 2712010435498459134, 3244011567867501694, 2785013476962082102, 2397246988702719798] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_7_2_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_2.l T5_5.l suffix547 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_2.l T5_5.l ([0, 3298274683899615170] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_7_2_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_2.l T5_5.r suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_7_2_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_2.r T5_5.l suffix549 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_2.r T5_5.l ([0, 5, 2739907366110632394, 5, 5, 2533313692792002266, 5, 5, 5, 3073604669247854954, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_7_2_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_2.r T5_5.r suffix564 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_2.r T5_5.r ([0, 2434146238656945010] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_7_2_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_2.l T5_5.l suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_2.l T5_5.l ([4095692891253382598] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_7_2_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_2.l T5_5.r suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_2.l T5_5.r ([3073287496748772614] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_7_2_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_2.r T5_5.l suffix568 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_2.r T5_5.l ([0, 9, 4222021872893566110, 9, 3825959737506143558, 3861751434483605270, 5, 9, 5, 3344154326405749830, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_7_2_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_2.r T5_5.r suffix580 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_2.r T5_5.r ([0, 9, 9, 9, 9, 9, 3555155167878225918, 3081916799110823934, 9, 9, 3217842816679943646, 2911220329198198782, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_2_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_2.l T5_5.l suffix598 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_2_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_2.l T5_5.r suffix598 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_2_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_2.r T5_5.l suffix598 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_2.r T5_5.l ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_7_2_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_2.r T5_5.r suffix602 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_2.r T5_5.r ([0, 2830885174617578378, 2488418509499931894] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_7_2_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_2.l T5_5.l suffix605 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_2.l T5_5.l ([0, 4003707664835492610, 4129932119705131234, 3697463427112417658, 4608017255207384970, 4607393213303814266, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_7_2_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_2.l T5_5.r suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_2.l T5_5.r ([3472282942570842978] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_7_2_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_2.r T5_5.l suffix613 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_2.r T5_5.l ([0, 3967775384514075830, 3535333217647762622, 3544981879209860510, 3368699791193235206, 3563120153199647322, 3463399271783472002, 0, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2576065716621565366, 2278828450285239614, 1630309778129944574, 2323864515780943358, 1990598443777121662, 9, 1297439547726241670, 3481288915195919926, 2936353866847378838, 2576786077301981182, 2189160416859668478, 3090250267430493302, 2702448633780903222, 5, 1874480618385972982, 2883058948645067958, 4517759604041456798, 4409031587442966014, 4004924738014027222, 3959189958824042462, 0, 21, 4608246073121822874, 5, 3924072338915596970, 5, 4437597771066775410, 5, 5, 21, 4609375790746949922, 4609525800927434266, 5, 5, 21, 4608042333606107370, 4607400742809794978, 21, 4607937944006796706, 4608469407915005842, 4607841110050756658, 21, 21, 4609085253830440554, 0, 4607630922135738698, 4048903188114733490, 3680486906618977106, 3396250377748749326, 4193990344259426306, 3662323695931988098, 3316280362912455194, 3027672098492390066, 4608813343137552258, 4608330030425716730, 4536949220246034906, 4284281894910040730, 4609218367059236458, 4401666099780114146, 3997018754167871666, 3735476067910031690, 4327967030634825618, 17, 4012714829429086714, 3413736220832066066, 4607261203256911338, 3913636492107654842, 4282931627409307898, 3458772895743621474, 4607630131695650410, 4608201255080396834, 4607489316998031562, 4608540475699643610, 4608017572029687034, 4608637164095059666, 4607956154063697754, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4608015190066216126, 4247103384483536302, 3442246309182971678, 3036443595600044006, 3915292730867063450, 3572579895718452050, 5, 2604850732691627390, 4609250928402135466, 4608829171060873842, 4537614297580182998, 4149830479211667110, 4609752803827759242, 1135, 5, 3425341183600106510, 0, 2937854252262890678, 2622219996318670190, 2325716134663298534, 2010147819335196302, 2659097410013240210, 2370577054958623774, 5, 1830461377039310150, 3627582164691852202, 3343495113467763806, 2920789238683278622, 2623261735846419910, 5, 2965667845611985682, 5, 2362422582411533414, 3517318493005839734, 2891318445441105126, 2558666837953036286, 2089932352314073086, 4125304464116718714, 2702203231626337574, 2806676640724226046, 1739267788901457694, 4608192029749943202, 4544139653464513894, 3716922665076793262, 3108422839800406014, 1135, 1135, 1135, 1135, 17, 3634411147480661214, 17, 3742498483463862562, 3260613503434877314, 3571361114044595130, 2945361194892860322, 4535131218291804906, 3895620534751701770, 4607363613597638142, 3859591050822913438, 4607558738156206026, 4102786607530297522, 0, 4580165759364983442, 3841576283525671562, 3491085765647600878, 3296639685754359390, 4607574849145268490, 4012713447536298402, 3554312082743524622, 3098763172565073438, 4608041066659039434, 4058886763544579086, 4608969088823830250, 4608718499191564178, 4140963107534293538, 4437532180088822770, 4291935228872279890, 3670439308955289554, 3134509961932401378, 4607732894661404122, 3761556829501982962, 0, 3305648494670129794, 2891317706858916474, 2738194272231247246, 2341878106125249782, 1135, 2792238910336076282, 2485993062859345390, 2017619336983039294, 4607293849732163970, 3868598576252824010, 4228884532907691646, 3296640625316564350, 1135, 1135, 1135, 1135, 17, 2810251501155961650, 17, 3206569114120751162, 17, 2666136497998416578, 2314856328157579946, 4120799069154011130, 3598382109329025106, 3706510879461681866, 3188553835038444210, 4373000901765228106, 3679447203328026386, 3841574922470853098, 3116496477412280834] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_7_2_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_2.r T5_5.r suffix844 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_2.r T5_5.r ([0, 2855289605212348022, 2981391000486419410, 2485995016057626238, 3697462975025610134, 3404904586266935294, 2828268152529612686, 3814557351533583478, 3062456067692768342, 0, 2252432632421817926, 1774426987738185542, 1, 1, 2018935953640398022, 1586146539187740038, 1478890614366936550, 1059713102276206238, 3000773336323071278, 2567860871032217118, 2253615074985909902, 1, 2650099521719114666, 2262394464813194326, 2037908601825139966, 1650282666773192110, 2449965836628282478, 17, 1684353668570898342, 1, 2170743325635157166, 1801448113317026870, 1189274966093266942, 788138189159546822, 3463275953710308526, 2792239678262348830, 2504474846726471678, 1945589109431762942, 3315027520994155582, 2567148542628486190, 1135, 1450704032577363966, 2440959327864422398, 2495001480949828506, 3251605659188858150, 3440757659615775066, 0, 2053648125018360966, 2413936756368673290, 1693360541618703542, 1459173592856734798, 3278627420296612322, 17, 2693158962393459918, 2278828209017498702, 1135, 2720181771070024026, 1135, 1936555152934317182, 17, 2774223291998235290, 3179548048425133978, 2621101188290513426, 2260813647559805466, 2495001617659431950] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_7_2_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_2.l T5_5.l suffix909 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_2.l T5_5.l ([0, 3950246021350561026, 3616592809643357690, 3388083507338834054, 4599551617237258974, 4229891598617883674, 1, 3976686570451428126, 3440758188718769306, 1, 4607964487945134110, 4607191041502208030, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_7_2_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_2.l T5_5.r suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_2.l T5_5.r ([3562584798555005534] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_7_2_5_b22_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.l suffix925 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.l ([0, 3162309411267942682, 2855651589761276346, 5, 5, 2946453623518795642, 13, 5, 1847772943375932018, 5, 3509539812640036842, 5, 5, 5, 3271280186917795418, 5, 5, 3377707673717831538, 2954369386004301818, 2792239602474564138, 2377908582634723922, 3332672218781922602, 2810254661931714106, 2467981091131226234, 1990599581918378266, 4607480986061092018, 4066759026053797274, 3824223674999773202, 3413824947116579042, 4580899691105464734, 3797115026302489470, 3527545063775147450, 3027166616392668834] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_7_2_5_b22_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.r suffix958 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.r ([0, 1829085721223240706, 13, 3126456913546647666, 2460350367158770298, 2117703288144010002, 2190486447960627570, 17, 2053649486689852010, 1801447924703652466, 13, 1657333192179227002, 13, 3431751444285466258, 2945362607304173378, 2801247514140285282, 2332873109940296106, 3224990747951539386, 2450529942204086178, 2018017252268144714] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_7_2_5_b22_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.l suffix978 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1955000681337199862, 1540291708904922486, 9, 9, 1469034456252685226, 1067889003342281750, 9, 9, 2739554762948090610, 2342829458559343522, 5, 1577784311761870222, 2388766891016460658, 1956025979453315634, 5, 1181907624031952006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_7_2_5_b22_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.r suffix1011 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.r ([0, 5, 933045180125158870, 5, 5, 5, 13, 5, 5, 1568734235122998382, 5, 5, 5, 1262823875197017026, 5, 5, 1261015918491188518, 1076368402354601158, 617554926373273302, 374149676486155966, 716344607315008606, 436919274897620086, 167590998275677694, 5276865477107150, 1891968612642593902, 1405131647472524550, 1140548558051614278, 626685644374023966, 1451152728637053698, 986886452220738450, 726683847223156030, 167815727892405782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_7_2_5_b22_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.l suffix1043 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.l ([2766912077158159142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_7_2_5_b22_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.r suffix1044 = some suffix1045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.r ([2280171610919359626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1045
  | decide +kernel

theorem ok_root_7_2_5_b22_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.l suffix1045 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 888584933462038970, 491912268083608162, 9, 9, 186586573474428746, 6090924888197178, 9, 9, 1911913487014041466, 1389056666888050786, 5, 583377796550630282, 1052535911994102774, 700622002608035266, 89006526710159666, 7392230797343186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_7_2_5_b22_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.r suffix1075 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.r ([1235793645525800858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_7_2_5_b22_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.l suffix1076 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.l ([0, 5, 4167848140965156394, 5, 5, 5, 3988126583025087634, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4608777859154047934, 4608329765199221710, 4608962470076356018, 4410285756950517322, 4609191610432860542, 4608769999229571398, 4492458677449528118, 4104692279627748350, 4609261686582657862, 4609815286626587810, 4609543084341540050, 1, 1, 4610290644882608814, 4610080109716968110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_7_2_5_b22_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.r suffix1107 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.r ([0, 3816250925555775170, 3055493917240727826, 2757939983267404194, 2839690759970494466, 4546599324347397394, 13, 5, 3407144372494407746, 5, 3173317977722328890, 4472663765712557066, 3832950308721567010, 3950386946852869914, 3225096300798703602, 4040991102576181918, 3415254637539079514, 2847502017504155242, 4608919059798647622, 4608427019746870062, 4609147878521607442, 4230353392595596738, 4609332836830429502, 4239668454989480454, 4456606497073533678, 3726574757018702962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_7_2_5_b22_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.l suffix1133 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3501516122610473226, 1135, 5, 1139, 3452851403884598246, 1139, 5, 1139, 5, 1135, 5, 1135, 5, 1139, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_7_2_5_b22_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.r suffix1166 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.r ([0, 5, 2145792992240212794, 5, 5, 5, 1902924213807749754, 5, 5, 5, 2704802217990298146, 5, 5, 5, 5, 5, 5, 1135, 1135, 1135, 1469724957016595814, 1139, 1143, 1139, 1141455005862075446, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_7_2_5_b22_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.l suffix1199 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.l ([3492844596843516302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_7_2_5_b22_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.r suffix1200 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.r ([3109651978171724462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_7_2_5_b22_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.l suffix1201 = some suffix1230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2903602395067979106, 2479903867056166458, 5, 1570395970720504234, 2499154176680923630, 1958282983731368726, 1391223868005291818, 945033721545758738, 5, 3399460452965553250, 5, 5, 1, 3130001420175061366, 5, 2003968778022426218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1230
  | decide +kernel

theorem ok_root_7_2_5_b22_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.r suffix1230 = some suffix1257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.r ([0, 5, 13, 5, 5, 5, 5, 5, 5, 5, 5, 1993119772866254618, 1551336138399332354, 1151262546326461026, 646516752926120754, 1534271717709894914, 1200512764201367114, 422264785023801602, 7498513474820562, 2993802681677518138, 2525028450536879650, 2030128397442619594, 1615511736759097738, 2625088406451049190, 2147095517736719506, 1589338944615487306, 1116153524330174506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1257
  | decide +kernel

theorem ok_root_7_2_5_b22_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.l suffix1257 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.l ([3733491933394867514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_7_2_5_b22_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.r suffix1258 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.l T5_5.l.r ([3071462882208310938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_7_2_5_b22_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.l suffix1259 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.l ([0, 9, 9, 9, 9, 9, 9, 9, 3188590098573715850, 2621101927770089946, 9, 1738985189600664734, 2792854311591241538, 2251974374038038562, 9, 1298107767328840530, 9, 9, 9, 2756209272154318874, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_7_2_5_b22_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.r suffix1285 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.l T4_2.r.r T5_5.l.r ([0, 1729389527851207354, 17, 9, 9, 1297044273129728522, 1130411211345373730, 9, 9, 2206771114029812234, 1900526553999706658, 1351350664421289190, 1022324412551253254, 1783433260510292178, 1468181441020455226, 914959223820987330, 581402958283107330, 17, 9, 9, 17, 9, 9, 2431950485379688562, 17, 9, 9, 2197763579852506922, 1918540660527736746, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_7_2_5_b22_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.l suffix1316 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.l ([3000337966717673478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_7_2_5_b22_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.r suffix1317 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.l T5_5.l.r ([2468227682443739318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_7_2_5_b22_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.l suffix1318 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.l ([0, 9, 9, 9, 9, 9, 9, 2280082083132212314, 1712140952511276418, 9, 9, 1614279826319581358, 1041769099603771982, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_7_2_5_b22_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.r suffix1341 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.l T3_7.r.r T4_2.r.r T5_5.l.r ([0, 788340104717199554, 535954013789522226, 9, 9, 293348946374436618, 67949243069056946, 9, 1198317625295726242, 779175280162490258, 393003762577533514, 77439866661866170, 545894165840258014, 239324098878997842, 6230919305824362, 5984770250713330, 9, 9, 9, 9, 9, 9, 9, 1810454372994901266, 1531231436423112218, 9, 9, 1315393017832497790, 950320295161299894, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_7_2_5_b22_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.l suffix1372 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.l ([0, 21, 4607665003525349982, 4608147964410029038, 4607427286186673142, 1, 4563033949586145286, 4608601384057102630, 4607885254212468902, 21, 4608803504412959566, 21, 1, 4609559882488283454, 4609234899408969998, 4607496349589136054, 4219879407980602222, 1, 4598867734488162310, 4427142151682244614, 4608173974355657262, 1, 4581535350159761414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_7_2_5_b22_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.r suffix1395 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.l T5_5.l.r ([0, 4382010415486460598, 3760513709976503306, 3949664628364748050, 3305650019123422762, 4409349102037532678, 3913636690012643630, 4165838278154076486, 3278629117244490654, 4608298390271451638, 4607744678843105726, 4608298227255247678, 4607542420452492062, 1, 4437091927185375238, 4608769303445692590, 4581022835519733782, 17, 3661433432068211858, 3224584508714616178, 1, 3679448642058322334, 3760513027706470870, 3224584886764118886, 4607620250025673214, 4282930480714482318, 1, 1, 4445974809258246150, 4265259559270883334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_7_2_5_b22_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.l suffix1425 = some suffix1458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.l ([0, 4608085533725111994, 1139, 3253191539190823842, 1139, 4136548861802558006, 1139, 2758587825552267602, 1139, 4609453307655939354, 1135, 4492991546534639826, 1135, 4610043083865825950, 1139, 4268784134689658378, 1139, 4607187306202948786, 3760511550837253618, 9, 2882678205354101114, 4607618710065840366, 3868598285869138550, 9, 1139, 4608696066779947974, 4608146736193078198, 3789444842365708034, 3923919512795506498, 4609153841515438390, 1147, 3916047009397826698, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix1458
  | decide +kernel

theorem ok_root_7_2_5_b22_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.r suffix1458 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.l T4_2.r.r T5_5.l.r ([0, 1135, 1135, 1135, 1135, 1139, 1143, 1139, 1139, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 3170540609327294154, 2738195448717567850, 2413935159736027634, 2017619045077223954, 1143, 2549044651108058538, 1139, 1143, 4607320436159316894, 1135, 1135, 1135, 1143, 1143, 1139, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_7_2_5_b22_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.l suffix1491 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.l ([0, 1, 1, 1, 3780150893192454150, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_7_2_5_b22_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.r suffix1508 = some suffix1509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.l T5_5.l.r ([3172112365061316614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1509
  | decide +kernel

theorem ok_root_7_2_5_b22_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.l suffix1509 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.l ([0, 3754052057159331846, 1147, 2092979254584342058, 1139, 1, 2407582176034471942, 1193328621348508142, 404434414308250550, 4322415695235284998, 1147, 3530819164254237518, 1139, 1, 1, 2751697046926717438, 2062646562660245638, 3689962692818894854, 3351564453151465478, 9, 1147, 1, 1, 9, 1452298502006170118, 1, 3943052810317893638, 4006989815389380614, 1147, 1, 1, 3083977355520475142, 2561591002692792326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_06
