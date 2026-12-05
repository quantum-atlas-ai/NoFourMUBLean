import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_11.v).add v.v) T1_0 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7716691650186566, 7672959483703150, 8828331992625030, 593751028518793214, 531421119486529030, 1589001017118846286] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2169425979834769406, 0, 3371606434964839130, 5, 647757491235081238, 1062027084628749106, 2083970366037830178] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix13 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 5, 2939719515695266146, 1985885121752323586, 3443559613310441882, 2795419688773883570, 3601317412697282938, 3128685914969085650, 0, 1895258822801363726, 2606712982368949102, 0, 0, 3461186653765245250, 5, 5, 5, 0, 5, 5, 1579474557562572806, 8141486943046266, 1372428012866038410, 8132639620819314, 1453501602511661490] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix40 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 13, 9, 3710209625165935598, 0, 2949453132847247414, 1706361960152276998, 0, 3434332718849070602, 3484127298116916794, 0, 13, 3110671792075707174, 2597503430738472966, 2237025863706238982, 3109879521445156434, 2317299387602047470, 655655508243013886, 7636523770865634, 350128490289592754] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix60 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3580368071629580762, 0, 0, 4373000781027396282, 4607415762211638294, 4210870623446592346, 4409485836826471386, 4409037236510264170, 0, 0, 0, 3923866734547414126, 1197962070003908494, 79235804307390462] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_5.v).add v.v) T1_0 T2_11 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix74 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([4329544843131886106, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

noncomputable def run_root_5_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_5.v).add T4_1.v).add v.v) T1_0 T2_11 T3_5 T4_1 v

theorem ok_root_5_1_0 : run_root_5_1 T5_0 suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_5_1_1 : run_root_5_1 T5_1 suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_5_1_2 : run_root_5_1 T5_2 suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_5_1_3 : run_root_5_1 T5_3 suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_5_1_4 : run_root_5_1 T5_4 suffix76 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_4 ([0, 4608041336646199986, 4608449834819611594, 4608942840865303386, 4608739857057647670, 4609338631005440906] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_5_1_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_1.l T5_5.l suffix83 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_1.l T5_5.l ([4607548755864996362] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_5_1_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_1.l T5_5.r suffix84 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_1.l T5_5.r ([4454065900905236762] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_5_1_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_1.r T5_5.l suffix85 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_1.r T5_5.l ([0, 4607768309526932370, 4607337335613967178, 4607732644219505602, 4608058756472081202, 4607680584887052962, 4608379439983094698, 4608058348526029602, 4607231679166885038, 4607285087101627274, 4608111511232392302, 4607627739307478046, 4607891326147898202, 4607495493674126082, 13, 4607890707849137034, 4608181803182951162, 4607847560540203610, 4608502422307220330, 4608225234035231442, 17, 4607380946720214182, 4607944613588609978, 4607460880330959698, 4608260890429639758, 4607794646299823106] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_5_1_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_1.r T5_5.r suffix111 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_1.r T5_5.r ([0, 4607188132879370682, 4607600995024685610, 4382008168497793826, 17, 4607380414631262978, 4607390237095217498, 17, 4607811757970147778, 4580165706958788562, 4093777393476144010, 4282929260624464450, 4508108601883798322, 3787533164577868082] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_5_1_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_1.l T5_5.l suffix125 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_1.l T5_5.l ([0, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_5_1_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_1.l T5_5.r suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_1.l T5_5.r ([4607777927023494842] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_5_1_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_1.r T5_5.l suffix131 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_1.r T5_5.l ([0, 21, 21, 9, 4608397281327622746, 21, 21, 4607698726576892642, 4608423999890943014, 4608032634183199610, 21, 21, 21, 21, 4608784154759498490, 4608572988720581106, 21, 21, 21, 21, 4607892137795570338, 4608590997077535738, 0, 21, 4607856901309631394, 4608406347567082502, 4608164429432286106, 21, 21, 21, 21, 4607936306463329414, 4607584548826467398, 4608191161081859222, 4607874536277503054, 21, 21, 4608371558180686958, 4608120912647138318, 21, 4607953572542450610, 4608538168795491358, 4608305008115813290, 21, 21, 21, 4608547042256710490, 4608024233117527214, 4607654883319778414, 4608296636972444870, 4607971198911982726, 21, 4607927665148316718, 4608503448111729814, 4608243997903604798, 21, 21, 4608679336031930946] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_5_1_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_1.r T5_5.r suffix189 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_1.r T5_5.r ([0, 4607637025479813218, 4526123949757408810, 4608032346936748234, 4607513648577009202, 21, 21, 1, 4553145572796033458, 4607461051752655418, 4174843213006080002, 21, 4526124679716971914, 4608015617657079962, 4607409125933811010, 4607847934412130282, 4607346823943439722, 4608278337237485618, 4607794707403232538, 21, 1, 4608758183658784330, 1, 4607338164735109474, 4111793016260716394, 0, 4607461154697489146, 4363994268162509258, 4607821373483174634, 4607311234829654482, 21, 4607285482146613610, 4608111781840726658, 4607698417365133618, 4544138458987490234, 4607434792016202706, 4273922309874117266, 4607426434017913722, 4327965952028502586, 4607751562883017586, 4607223935089052266, 4607522615830391546, 4327965368299170186, 4607935503804279522, 4607337318442948986, 4607848217149942394, 4607311801941010682, 4608269931260643930, 4607803730214914210, 4544138433360137186, 3976685095613663810, 4607469864865819650, 4174843032432618098, 4607470423206972298, 4264915600412936714, 4607839446629493642, 4598181482985925178, 0, 4111792414588573714, 4156829003458308018, 4508109207332173610, 17, 4039735438824155282, 17, 3760512090682206162, 3967676977840994098, 4048742595565487834, 3499303725047948538, 4436051356091356594, 3625403905006474022, 3562353758600693906, 3706469453339682882, 3841577064204044242, 3260612987763721674, 4607910279972292538, 4607321363250988154, 0, 21, 21, 21, 4608059220224067714, 21, 21, 21, 21, 21, 21, 21, 4607611100457232834, 21, 21, 21, 21, 21, 21, 21, 4608252562694129594, 21, 21, 21, 21, 21, 4607242154549414306, 4608191453399567114, 287, 21, 21, 21, 4608156690177607794, 0, 21, 4607575598824535578, 1, 21, 1, 4129807903750498346, 4409030754045741002, 3832570260103226818, 21, 4607479606053250746, 1, 4481088374390392130, 1, 4607663371246146566, 1, 1, 1, 3985692870628869986, 3458771912365696362, 4264915652305397378, 3508311233548706790, 21, 1, 4607488634493838514, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_5_1_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_1.l T5_5.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_5_1_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_1.l T5_5.r suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_5_1_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_1.r T5_5.l suffix324 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_1.r T5_5.l ([0, 4553145185795935494, 4607267357434400086] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_5_1_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_1.r T5_5.r suffix327 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_1.r T5_5.r ([0, 3886612605026249618] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_5_1_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_1.l T5_5.l suffix329 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_5_1_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.r T4_1.l T5_5.r suffix329 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_5_1_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_1.r T5_5.l suffix329 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_1.r T5_5.l ([0, 4607619630069050518, 4608112537368382434, 4607540663475063746, 4608389099178986758, 4607813041329532078, 4608380784172461010] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_5_1_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.r T4_1.r T5_5.r suffix336 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.r T4_1.r T5_5.r ([0, 4282929706596428594, 4607470723661998658, 4111793642629744514, 4246901073381304938, 0, 4481088149981924462, 17, 4535131680509152294, 4607391326770588766, 4228886837426621186, 4454066998759681254, 17, 17, 4427044954608471230, 3796541213564406530, 4517117368037149798, 3940656779513162418, 4607391378435763382, 4084771735501581050, 4066757422681369822, 4373002360244882774, 3742498559075543930, 3571361249929611482, 4607435711897389418, 4111793746345920250, 0, 21, 4318959190717418162, 4607708089047460866, 4589174953313667834, 21, 21, 21, 21, 4607374224050990318, 4210872911228898178, 4607708587103808662, 13, 4607453397805075502, 4228887387374774938, 4607778552381262910, 4499103141393656546, 21, 21, 4608156956011908034, 4607603197691324970, 3922642861947267898, 4607348076390296966, 4030729192673348506, 4607761655803075862, 4436053575383190442, 0, 17, 4003707182811244810, 17, 13, 4363995401832032346, 3805549211926578746, 17, 13, 17, 3670441180188821682, 3751505818804168802, 3197563237057332810, 3940657514170484714, 4147823010979399490, 3422743643602322554, 3440757753794840962, 17, 3688456141154035962, 3143520655599609530, 3778527004116904930, 4345981166605675490, 3472282959994464410] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_5_1_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.l T4_1.l T5_5.l suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.l T4_1.l T5_5.l ([4607627869338561026] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_5_1_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.l T4_1.l T5_5.r suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.l T4_1.l T5_5.r ([4589173743831615730] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_5_1_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.l T4_1.r T5_5.l suffix413 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.l T4_1.r T5_5.l ([0, 4608005512324475730, 4607636016623733474, 13, 13, 4608318005370219234, 4608005710052313634, 4608678112465783642, 4608431616097217186, 4607556499532074198, 4608111645076179906, 4607636665003838282, 4608458596603014262, 0, 1, 4607539765760552030, 1, 13, 4608173251546295398, 4607812577637075982, 4608502705477012598, 4608216660927982622, 1, 1, 4607461197747162350, 1, 4607812577473375526, 4607680288684944518, 13, 4608327063028157574, 4607979527478414390, 13, 13, 4607584257326001478, 1, 4607997067973660070, 4608251726114327034, 13, 13, 4607891567420058482, 4608422691665996950] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_5_1_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.l T4_1.r T5_5.r suffix454 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.l T4_1.r T5_5.r ([0, 4571158627861834290, 13, 4607583506630420730, 4400022314879297314, 4536061615290468674, 4346453034884339426, 4165834481110535130, 4400022636497906242, 17, 0, 4327964835823807354, 17, 13, 13, 4607240823412042618, 3949662793944975770, 4607715034979412850, 4237892066408200602, 4138813677210422374, 17, 4219879131793394658, 17, 4508108854959385782, 3679446859294296698, 4363993319603694506, 13, 13, 4607354893767068538, 3841576137103403306, 4418941636372556594, 3698013853355120794, 4075762900569304310, 4192857448414784558, 9, 4526122837276249462, 3350683795126299210, 3706467946712565954, 13, 4607847029096614010, 3933252166783314034, 3590802673985463818, 4589173482140199498, 4094594503499868866, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_5_1_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.r T4_1.l T5_5.l suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.r T4_1.l T5_5.l ([4608424336537389202] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_5_1_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.r T4_1.l T5_5.r suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.r T4_1.l T5_5.r ([4373333093185118718] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_5_1_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.r T4_1.r T5_5.l suffix501 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_5.r T4_1.r T5_5.l ([0, 21, 4608415007399471418, 4608977488656231122, 0, 21, 21, 13, 13, 21, 21, 21, 21, 21, 4608423592468998866, 13, 4608871609009760954, 21, 21, 21, 4609118097023330898, 21, 13, 13, 13, 21, 21, 13, 13, 21, 4608660855228377786, 13, 13, 21, 21, 21, 4609513569189653010, 21, 4609250425439225946, 5, 4608120750599637634, 4608845950882491398, 0, 4608380079865433142, 4608085402398485442, 4608705161511054398, 4608493909493124034, 21, 21, 4608907604660194310, 4608775564698897250, 4608147335562210534, 4607760393611955374, 4608450482784668934, 4608120603769949398, 5, 4608059606660795494, 4608670513824869590, 4608424232020003958, 4608555898755492950, 4608287566676642778, 4608933679658257510, 4608792676179938274, 21, 21, 4609162558322674726, 4609127168060746602, 5, 4607909884406885630, 4608661477456817494, 4608362316098481470, 4608261925549198510, 4608916727220415774, 4608740779841842390, 21, 4609242131332311938, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4608732275504819230, 5, 21, 21, 21, 21, 21, 21, 5, 5, 4609128056866454630, 5, 4608749057439566042, 4609346624217090770, 4609328680414390570, 21, 4609892171357087618, 5, 5, 4609179662278417274, 4610077563644139978] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_5_1_5_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.l suffix608 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.l ([0, 21, 21, 21, 4607583566710265474, 21, 21, 21, 21, 21, 21, 21, 4436051639482861610, 21, 21, 21, 21, 21, 21, 21, 4607803057230730506, 21, 21, 21, 21, 21, 4490094612159489834, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_5_1_5_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.r suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.r ([4607610440932533298] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_5_1_5_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.l suffix639 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.l ([0, 4608581192502986834, 4491210336954234314, 13, 13, 21, 4608721921905136738, 4222221413516306250, 3843945433725736162, 4608102423807519138, 4607539354258265986, 4590672157971818842, 4140153866315790066, 21, 4608049802338289234, 4609047436611856546, 4419746478901548442, 4311783233112909722, 3861361698480108778, 13, 13, 21, 4059977478871192310, 13, 3299520052611683354, 4608379123090893098, 4607776179468154322, 13, 3451789219061757434, 21, 4608484625565582310, 4231316573868681146, 3591875796449481826] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_5_1_5_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.r suffix672 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.r ([4608207471728800510] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_5_1_5_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.l suffix673 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_5_1_5_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.r suffix674 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_5_1_5_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.l suffix675 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.l ([0, 21, 1, 21, 1, 21, 21, 21, 4609399237886825470, 21, 1, 21, 1, 21, 1, 21, 1, 21, 21, 4547078720902899346, 3808717081548968430, 21, 1, 21, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_5_1_5_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.r suffix700 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_5_1_5_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.l suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.l ([4607549151110834426] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_5_1_5_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.r suffix702 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.r ([4183850516312450690] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_5_1_5_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.l suffix703 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.l ([0, 4607619227034323690, 4282929226348849442, 287, 4607398341841778882, 287, 4607355671122724922, 287, 287, 4553145607046155286, 3841577124282640922, 287, 287, 4607540826499320746, 4156829312778938810, 287, 287, 287, 4228885756579948610, 287, 3932605654164985658, 287, 4248039486888321974, 287, 287, 4598181577868405886, 3634411593466251722, 287, 287, 4607681633025362906, 3958671144576813330, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_5_1_5_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.r suffix736 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.r ([0, 3553346430983554794, 3679446151531771242, 2819259203292336830, 3859591394640053570, 3134512233274471118, 4264914000141054486, 2891704040247103494, 17, 3188554938584967098, 2576065707656615338, 3440757230413268842, 17, 287, 2648123568183874446, 9, 2729969139907785478, 9, 3440756622059487606, 9, 2694701531352502334, 1830143259120537646, 9, 2413935709416973778, 9, 2927347183032190386, 9, 287, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_5_1_5_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.l suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.l ([4608226931183609594] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_5_1_5_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.r suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.r ([4607576536568922726] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_5_1_5_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.l suffix767 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.l ([0, 21, 4607910125454378754, 287, 287, 21, 21, 21, 4609259810010219682, 4607954448870132506, 4607224811840137482, 287, 287, 21, 21, 21, 287, 21, 4608319161756214346, 287, 287, 21, 21, 21, 4115345787479498758, 4608227334213516050, 4607199107382523762, 287, 287, 5, 4221134684605650250, 4609682803674978754, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_5_1_5_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.r suffix800 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.r ([0, 4373002121586131502, 1, 4166855717446709254, 1, 1, 1, 3706470012163212770, 2999405107581715278, 287, 2738310382688964614, 4174845159413490430, 1, 4112533030996967430, 1, 3144693805729808390, 1, 2533443491794313222, 1, 1, 1, 3026427307395318294, 2027226084128489654, 287, 1514830923733426222, 2775426815631511558, 1, 3852748644840108038, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_5_1_5_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.l suffix829 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.l ([4608485140960544330] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_5_1_5_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.r suffix830 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.l T5_5.r.r ([4608049838513594774] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_5_1_5_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.l suffix831 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.l ([4195015099114841642] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_5_1_5_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.r suffix832 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.l T4_1.r.r T5_5.r.r ([3762660739981787438] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_5_1_5_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.l suffix833 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_5_1_5_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.r suffix834 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.l T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_5_1_5_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.l suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.l ([4610287687429833174] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_5_1_5_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.r suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.l.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.l T3_5.r.r T4_1.r.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_5_1_5_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.l suffix837 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.l ([4607918450341390418] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_5_1_5_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.r suffix838 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.l T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_5_1_5_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.l suffix839 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.l ([0, 4608146422206450314, 4174850684365342226, 3906749538087635322, 2830398024628069770, 4608810892150335834, 4004915213762093806, 4268075448841385690, 287, 4607311871463881982, 9, 4608189939099557334, 2861562823276189902, 4608024835883293718, 3458877716269545258, 287, 287, 4608880261215451610, 13, 9, 4483914725985359826, 9, 3192484795088398010, 1643352644630028830, 3335346703950683142, 9, 9, 2741651265153931570, 1183314003155240098] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_5_1_5_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.r suffix868 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.l.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.l T4_1.r.r T5_5.r.r ([0, 9, 9, 1588039113740386574, 9, 9, 9, 1263147687023289150, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_5_1_5_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.l suffix877 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.l ([4608943968363894066] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_5_1_5_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.r suffix878 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.l T5_5.r.r ([3717003103066640390] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_5_1_5_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.l suffix879 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.l ([0, 21, 3555981111220563974, 4593218627377804914, 4448413764379099170, 21, 21, 21, 2310273546168229894, 5, 2848028968370574650, 3686884055476868938, 287, 2461669532670891058, 3219095470840223706, 1733647171762262342, 1994371255054823582, 2868789361976915266, 1490688405428281630, 1490689049236930894, 5, 5, 873406222685434566, 891711321350189622] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_5_1_5_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.r suffix903 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.l.r.v).add T3_5.r.r.v).add T4_1.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.l.r T3_5.r.r T4_1.r.r T5_5.r.r ([0, 1957001354347995142, 1525543353593503750, 1, 1, 1, 1650141854052835854, 1070205807487557982, 9, 1398767580110114822, 980763130560094214, 1, 909152848885932038, 1, 9, 377878837676154958] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_5_1_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_5.r T4_1.r T5_5.r suffix607 = some suffix919 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_11.l T3_5.r T4_1.r T5_5.r suffix608 = some suffix919
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix829)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix701)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix673)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix638)
            · exact ok_root_5_1_5_b23_b0
            · exact ok_root_5_1_5_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix672)
            · exact ok_root_5_1_5_b23_b2
            · exact ok_root_5_1_5_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix675)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix674)
            · exact ok_root_5_1_5_b23_b4
            · exact ok_root_5_1_5_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix700)
            · exact ok_root_5_1_5_b23_b6
            · exact ok_root_5_1_5_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix765)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix702)
            · exact ok_root_5_1_5_b23_b8
            · exact ok_root_5_1_5_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix736)
            · exact ok_root_5_1_5_b23_b10
            · exact ok_root_5_1_5_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix766)
            · exact ok_root_5_1_5_b23_b12
            · exact ok_root_5_1_5_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix800)
            · exact ok_root_5_1_5_b23_b14
            · exact ok_root_5_1_5_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix837)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix833)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix830)
            · exact ok_root_5_1_5_b23_b16
            · exact ok_root_5_1_5_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix832)
            · exact ok_root_5_1_5_b23_b18
            · exact ok_root_5_1_5_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix835)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix834)
            · exact ok_root_5_1_5_b23_b20
            · exact ok_root_5_1_5_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix836)
            · exact ok_root_5_1_5_b23_b22
            · exact ok_root_5_1_5_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix877)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix839)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix838)
            · exact ok_root_5_1_5_b23_b24
            · exact ok_root_5_1_5_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix868)
            · exact ok_root_5_1_5_b23_b26
            · exact ok_root_5_1_5_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix879)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix878)
            · exact ok_root_5_1_5_b23_b28
            · exact ok_root_5_1_5_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_5_1_5_b23_b30
            · exact ok_root_5_1_5_b23_b31

theorem ok_root_5_1_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.l T4_1.l T5_5.l suffix919 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_5_1_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.l T4_1.l T5_5.r suffix919 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_5_1_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.l T4_1.r T5_5.l suffix919 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.l T4_1.r T5_5.l ([0, 4607434243085782550] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_5_1_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.l T4_1.r T5_5.r suffix921 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.l T4_1.r T5_5.r ([0, 3778526016903842830, 3035432516969654762, 3449762751580208598] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_5_1_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.r T4_1.l T5_5.l suffix925 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_11
