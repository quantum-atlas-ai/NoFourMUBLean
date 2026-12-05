import MUB6Joint.FirstArithmetic.Parts.Slab06_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_9.v).add v.v) T1_6 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1134904821198702858, 1901622949100145626, 0, 61655582686517834, 404043108438948410, 0, 0, 0, 13, 7682271657035994, 7976845709290154, 0, 13, 7427731602973598, 3072421680988036102, 0, 2721655635971152722, 0, 0, 2217226766224788790, 2298599423464610786, 2489546603081230586, 2291371288715601994] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix23 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 171134630478583874, 783623123608491818, 0, 1993775440023493910, 1821979668760911534, 744819837552819614, 1219468352132807838, 539363278346149886, 7741169299438630, 7161404556975382, 0, 21, 0, 3234906489033149322, 0, 2010506953275719582, 779982743118209022, 944050490103861246, 6669329994251902, 330339602767138814, 36876619721211614, 13, 1425762622102370114, 890107436477853814, 13, 13, 3035901135010635158, 9, 0, 9, 0, 0, 0, 3083942932653852610, 3191550065489971442, 2445415706740856938, 2624873983126506162, 0, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix66 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 4256372853131181310, 1787018663026996890, 0, 3046729134089058946, 3181168619580562646, 2360612687215328318, 3590723507642817218, 13, 2335274742819220502, 1659796371751336506, 1271844689023859950, 2568538334388533898, 0, 402070492955016090, 2883807900624423450, 0, 0, 4093777619344522702, 9, 4192856464331922434, 3904626504909188126, 17, 3449763587049540570, 3643417984714320802, 3377705770000460730, 17, 0, 3589997845903163390, 3670658792119435262, 2522021488018292182, 2738194751226527086, 3923237813997436054, 4111791147396922846, 3314654589297712066, 3260611861844839418, 2460909339287547462, 2811618664613687294, 1207848971821400062, 1819855560425734142, 3136123828446079970, 3459833245718867310, 2738861481624116382, 3008409325429423622, 2649141332403313974, 2936580060099223302, 0, 3751504194304716718, 17, 3904626148669902230, 17, 17, 2395920965124689918, 3904985921294323542, 3125503568365964702, 17, 3134510303512944326, 0, 1891518408339995570, 17, 17, 265973386016980510, 1085373929414295054, 2035632313177062362, 2314856060968598542, 17, 2305848462064041326, 0, 17, 17, 17, 17, 17, 17, 3472279872559959398, 3287633138014489862, 0, 17, 2756209107918146506, 3499302011120807254, 17, 0, 17, 3134511407578737926, 17, 3152525479838690486, 17, 17, 0, 17, 9, 2749327691389348098, 0, 4519239875340126826, 3353193811309857522, 0, 4608049826518289598, 4499101603355987510, 4607345487395007726, 3949662196533562622, 0, 3861467249687358974, 4284242776073736190, 3906204179708373986, 4211951974996299086, 3100939455694114070, 3609212895283522702, 4247532308885614590, 3626761101165046822, 3851171424494702102, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix178 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 3377704898692508886, 0, 17, 3664411095847112710, 3599774687789894474, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix185 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3880072009660272646, 3699813876066415550] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix187 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix188 = some suffix192 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([21, 4609558373625850146, 0, 4609663334599198410] ++ tail) = some tail from by
      intro tail
      rfl) suffix192
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix192 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 3635637400281056030] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add v.v) T1_6 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix195 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix195 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 4345980466853166382] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_2.v).add v.v) T1_6 T2_9 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix197 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([0, 0, 3887981771613003782, 4608061913126101198, 0, 4131097626217676806, 9, 3996305952988905478, 9, 9, 4203762227006529542, 4257778378136354822, 4590904850075672582, 4510297066838466566, 4608104832148689046, 9, 4609076628267377270, 0, 4609666147910598878, 3933034559501932634] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_8_2_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_8.l suffix218 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_8_2_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_8.r suffix218 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_8_2_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_8.l suffix218 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_8.l ([0, 3905226748726304774, 4202780652936445958, 3985693180931973606] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_8_2_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_8.r suffix222 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_8_2_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_8.l suffix222 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_8.l ([4436054186087310086] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_8_2_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_8.r suffix223 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_8_2_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_8.l suffix223 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_8.l ([0, 4274496216557461510, 0, 4248059086272946182, 4212030143225257990, 4148333493680513030, 4221275137471176710, 4193756835614285830, 4167275819295211526, 4058631194528063494, 4311311705270984710, 4337862901305499654, 4293341111149854726, 4265796348049809414, 4293526168237637638, 4293121780138426374, 4266583597846593542, 4203093665027325958, 4589756174281723910, 4527075631844823046, 4527066638082920454, 4490096985918345254, 4608139828334399550, 4607348334975619206, 4599383802856161286, 4607771084009078854, 4608443542378934294, 4607709313781297206, 3544341108318855782, 4445897253967962158, 4039913581207134854, 0, 4194491197259358214, 4131010103424065542, 4122521503959310342, 3959917306647519238, 9, 9, 3816180556511682614, 4284747839032197126, 4248376260916461574, 4230818889587761158, 4122372185440477190, 9, 4203621937011572742, 9, 4050649100417056774, 9, 4499641158916235270, 4464363920625307654, 4400482733465440262, 9, 4400966810462724102, 9, 4238854815904317454, 4563636660992614406, 4608105618738880518, 4572731649253253126, 4554088673992040454, 9, 4527406086401409030, 9, 4446437989868396550, 0, 13, 3324351414093881830, 4031689234205974718, 3707500429947232534, 2666632355230729394, 13, 3388303408125985286, 13, 3413736838738609038, 3288005957181383478, 17, 4075766241458586062, 17, 4067489332353728966, 3752246154564485702, 2504054167499089546, 4562981567821062150, 4472082897743675822, 0, 4410171063726891014, 4365618487287627782, 4365187637953650694, 4365759606851600390, 4383439951621095430, 4347850589659758598, 4320486159317876742, 21, 4464539341185867782, 4464724527030353926, 4420083998259249158, 4419820283257315334, 21, 4607831871025352918, 4608149109892276358, 4608724837075812438, 4608184040886632598, 21, 4608548829756088550, 0, 17, 4391369527207018502, 17, 4427856201679536134, 17, 4274760116938358790, 3440758738407392046, 4607964521550635014, 4535941854438449158, 3940657506889278134, 4545297065883336710, 4391299906138177846, 4446332060308135942, 4129967983089758590, 17, 17, 4481089521045963158, 17, 4607339084303327742, 4607788436213170566, 4607761743184478630, 3616397908189922730, 4608418052111581374, 4481591800222761582, 0, 4356963685468495878, 4347692844167553030, 4321066709560655878, 4257761503242698758, 4339142972648824838, 4311919339836645382, 4303272419354607622, 4195010433118699526, 21, 4437967043825360902, 4402298525633593350, 4375092442112278534, 4411323643344887814, 4411191951254487046, 4384486651839807494, 4330338195499958278, 4608883651896598558, 4608461637247385686, 4609015369878282286, 4608549426341306446, 9, 4608769783714897958, 4609279510089957390, 4590904824188567558, 4608742914764390558, 4609226300176285814, 4608892216425996454, 21, 4609033460489470070, 4609464056437407822, 4609226819866837094, 0, 4320196687237234726, 3590169345601512182, 4104138254508802110, 3063327354422023150, 4014409309287112966, 3316034708324692878, 3726372447307587934, 2757781868870603930, 4482642804355596294, 3914745178128929374, 4347728269635788806, 3500567944474563358, 4266857179032522894, 5, 4059946683013501110, 3118439274991801342, 4607683569964466398, 4607542806781927598, 3152527880766785018, 4410061971137577238, 3571820695205184586, 1703, 2990847547491616178, 4608184638112620854, 4291939041472332638, 4608237234399568182, 3823564388637639890, 4608576459120279774, 3950474907633075110, 4607762463961033102, 3175046372475235118, 4228887760921367158, 4607296609782252038, 4580283609863901734, 3242599563045742298, 4607646981222720214, 3715476764548859514, 4607911881311822574, 4219880991514191178, 0, 4608052154919133686, 4608724604703273398, 4608095796006597190, 9, 4608382291564716470, 9, 4608478790730793462, 21, 4608486981803721342, 4608689948821152230, 4609226084975247798, 4608839177367740974, 4607602518862328970, 9, 4608007482277188666, 21, 21, 4608425065027138618, 0, 4228887490472260714, 4607454664855241382, 4607260987440980774, 2918340222899357802, 4607594685583090494, 4607550267090273246, 3359692299539179570, 4608017288554300118, 3967679361051444730, 1703, 1703, 4012714235396650754, 4282929543556527874, 4607400853227136298, 4607321086985885282, 3170540693847067218] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_8_2_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_8.r suffix458 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_8.r ([0, 2251808084326148170, 2972383385338005298, 2783233012694300906, 2702167046218402506] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_2_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_8.l suffix463 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_2_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_8.r suffix463 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_2_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_8.l suffix463 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_8.l ([0, 21, 4607382885716681142] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_8_2_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_8.r suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_8.r ([3463274860176173066] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_8_2_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_8.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_8.l ([4607859131608315058] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_2_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_8.r suffix468 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_2_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_8.l suffix468 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_8.l ([0, 4607735857977361046, 4608856599276642518, 4607981526432215734, 4608822311897948638, 4608281541717054318, 0, 5, 4474514337785602054, 4483407385667633158, 21, 5, 4456684888998215686, 4447633967227617286, 5, 5, 5, 4609173455355371774, 4609253173991399614, 21, 4609472870158500038, 4609701341161627934, 0, 5, 5, 4519234268144783366, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4608575780909777294, 4607674594437804806, 4608742631958602166, 4607524889736647622, 4608945594538557766, 4383167917618270974, 1703, 3933115569456288866, 21, 5, 4609164488133960230, 4545472125711946858, 5, 5, 4609569610663596494, 5, 4608855827451802890, 5, 4609780042871190414, 3861900849991128802, 21, 4481087911447250802, 4607559694936229330, 0, 4609138004255261294, 0, 21, 17, 4608148040839390226, 3931649151801985034, 4608452403285304078, 4607322458206610754, 1703, 4418038813198264202, 21, 4607426006697183258, 21, 4608052065976857978, 4609058573804618742, 4608156932409587586, 21, 17, 21, 17, 4607980442072467034, 3652425450374335154, 21, 4418036601383332770, 4608837470035999354] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_8_2_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_8.r suffix556 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_8.r ([0, 3562354619516770330, 4085239454552299186, 3000684668505823618, 1874507410433908022, 3424065983755589986, 5, 17, 3197562481850162462, 3279835861960629718] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_8.l suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_8.r suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_8.l suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_8.r suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_8.l suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_8.r suffix566 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_2_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_8.l suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_8.l ([4071260047440628430] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_8.r suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_8.l suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_8.r suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_8.l suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_8.r suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_8.l suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_8.r suffix567 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_2_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_8.l suffix567 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_8.l ([0, 4219878419055512814] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_8_2_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_8.r suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_8.r ([3278626656253259006] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_8_2_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_2.v).add T5_8.v) T1_6 T2_9 T3_8 T4_2 T5_8 suffix217 = some suffix570 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_9 T3_8 T4_2 T5_8 suffix218 = some suffix570
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix222)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
            · exact ok_root_8_2_8_b0
            · exact ok_root_8_2_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix222)
            · exact ok_root_8_2_8_b2
            · exact ok_root_8_2_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix223)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix223)
            · exact ok_root_8_2_8_b4
            · exact ok_root_8_2_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix458)
            · exact ok_root_8_2_8_b6
            · exact ok_root_8_2_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_8_2_8_b8
            · exact ok_root_8_2_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_8_2_8_b10
            · exact ok_root_8_2_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_8_2_8_b12
            · exact ok_root_8_2_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
            · exact ok_root_8_2_8_b14
            · exact ok_root_8_2_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_8_2_8_b16
            · exact ok_root_8_2_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_8_2_8_b18
            · exact ok_root_8_2_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_8_2_8_b20
            · exact ok_root_8_2_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
            · exact ok_root_8_2_8_b22
            · exact ok_root_8_2_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
            · exact ok_root_8_2_8_b24
            · exact ok_root_8_2_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
            · exact ok_root_8_2_8_b26
            · exact ok_root_8_2_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
            · exact ok_root_8_2_8_b28
            · exact ok_root_8_2_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_8_2_8_b30
            · exact ok_root_8_2_8_b31

theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_2_11 : run_root_8_2 T5_11 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix197 = some suffix571 := by
  have h12 : allH [] run_root_8_2 suffix571 = some suffix571 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_3.v).add v.v) T1_6 T2_9 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix571 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix571 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 0, 3951303960274104326, 3001904716494927298, 4321064635889569798, 3236460861282481682, 0, 2029601713869470282, 0, 9, 0, 4510049998837354502, 4365591909531570182, 4609392385724248334, 4608891197727895598, 9, 4320855220670152710, 9, 4456244194146119782, 4564269004657553414, 4446885263862366214, 4609603354785902894, 4609251631642923150, 9, 4420145389939466246, 9, 4609656655195631694, 9, 4608425236977430718, 5, 4140331517442257814, 9, 4608750966919524494, 9, 4221739641268597550, 4608732937149976814, 4581912712954507934, 9, 4609032270273368270, 9, 4609321690487173718, 3029542928423335778, 0, 3907278405132793162, 3510574627531257274, 3056563242009623026, 2389748945501805370, 9, 3362448824243885530, 9, 2147113348812970978, 4303858758779221098, 4114425953810117762, 3263860689264621874, 2705185637672720946, 9, 3844676765712168146, 9, 2588729763350289130, 5, 5, 5, 5, 9, 3298966944379565994, 5, 5, 3717686759690073866, 13, 9, 3745113209049183986, 2714157652110981930, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4348800063907954926, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 1958130028964641634, 9, 9, 9, 9, 3426062486807270786, 2372768791650302642, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2588435343149300586, 9, 9, 4474645011810504710, 3444422489314588194, 4276953421483516366, 3039275599193376722, 3807258813287888130, 2803772840275343922, 3244854612543854266, 2461755158199548522, 4609347164324009074, 3110351274545330658, 3826170327158912578, 2957634047627877042, 0, 1606901064403991546, 1489799673953180710, 2201244274890025602, 1913796749746674814, 5, 1840662355591724302, 4610973798389019878, 2884749964442856990, 2398888343203249934] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_8_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_3.l T5_8.l suffix724 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_3.l T5_8.l ([0, 3868616006116929542, 2604184502171113106, 0, 4373380515822768134, 3932123659111494286, 3305648425600349282, 4301683819036487686, 3985693102734577886, 4031414257408012742, 3278627119717807062, 4463830542784622598, 4336973367047983222, 4364679994555756926, 3823561996276560662, 4401114665580711942, 4337272777564581894, 4608129778531135566, 3976719868417274366, 4427309112623100278, 5, 3188563330356737666, 4607804735271784742, 4183850661554418366, 4085667700125201442, 3571562434764207578, 0, 2269820838175070018, 2828266668079601250, 3449764489957782358, 2630108516453742202, 9, 2675143971222091922, 0, 5, 5, 5, 5, 2919608934471825162, 2009138540830521690, 5, 843589308471041630, 3405953078518609482, 2729749004425361442, 13, 1793980771299900362, 3397297825661318706, 2450780922656585914, 2191018817280703226, 1398007051584822494, 5, 5, 5, 5, 3252988951681562690, 2603867987798653506, 13, 5, 1477186003259873686, 0, 4545211789309399046, 4562504943037493254, 4608252271501553934, 4373176544537866702, 4491489934417313798, 4472846701625913350, 4608661693201363134, 4607610337644843158, 4607917423846945182, 21, 4599338642520702982, 4609074843461194006, 4608406044819018038, 21, 4607364656346649046, 4509225525083894622, 4013125784871892274, 4607892121363788326, 4481807313765586074, 0, 3832569925851091670, 9, 3985692691113427422, 17, 3152525558151402850, 9, 9, 4607329868125642838, 9, 3994697705576444870, 9, 17, 3035431387553970258, 17, 4120799554594714738, 3481392470862477346, 9, 0, 13, 2991502865701943218, 3735489606602937754, 2847735123166099466, 13, 1794666866412530642, 13, 3037449257451734946, 13, 13, 2811547996112116146, 0, 9, 9, 9, 1631160692448132010, 9, 988205874414341638, 9, 9, 2100278323269274250, 9, 9, 9, 2036449473843338286, 9, 1469844743565323678, 9, 2280228793802034002, 9, 9, 3679446833416795594, 5, 1720379566573780598, 3170539436784814530, 2172072034197671110] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_3.l T5_8.r suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_3.l T5_8.r ([1927546460075609350] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_3.r T5_8.l suffix859 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_8.l T4_3.r T5_8.l ([0, 1263585157935520602, 141625901903273446, 1867278614436309642, 1182423608545545310] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_3.r T5_8.r suffix864 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_8.l T4_3.r T5_8.r ([843976638623346110] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_8_3_8_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.l T5_8.l.l suffix866 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.l T5_8.l.l ([0, 4220979940166930438, 4030931877022216198, 1355, 1359, 4140289259715100678, 1431, 1355, 1359, 4347419198942543878, 1427, 1427, 1427, 4284712143584657414, 1431, 1427, 1427, 4589641343914995870, 3832570405763912478, 3725433073043502226, 3080679489638758018, 4608034334748536886, 4021722096449958390, 3725763235236803650, 1707, 4608148091784761574, 4481088614540571014, 4212045823833273246, 3571764985052788130, 4608513464279117982, 1431, 4374553993947378406, 1431] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_8_3_8_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.l T5_8.l.r suffix899 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.l T5_8.l.r ([0, 2954369037669155850, 1846482851192797106, 896223227320904490, 2801247358907253582, 1585274987821156386, 1359, 4678065164954822, 1431, 2287836001401726746, 1427, 986294996840196938, 1431, 1864498293759706978, 1431, 58897045441580286, 2134712539747432794, 2783231925017564738, 1693360059590408762, 788136518042455318, 3269620186725176738, 2458971343643244826, 1513215542736956410, 1431, 17, 1431, 842179413149535670] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_8_3_8_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.r T5_8.l.l suffix926 = some suffix959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.r T5_8.l.l ([0, 1355, 1355, 1389545208839781710, 177584474978566142, 1355, 1355, 1355, 1355, 1355, 1427, 1355, 1427, 1355, 1427, 1355, 1355, 5, 1982415863579409202, 5, 5, 2631967998654544186, 1707, 5, 601002090016956414, 3190290537596844138, 2351983136398637834, 2218075598989310954, 1488149412389969342, 3109692134194673826, 1707, 1993300237446872262, 1051713664605044510] ++ tail) = some tail from by
      intro tail
      rfl) suffix959
  | decide +kernel

theorem ok_root_8_3_8_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.r T5_8.l.r suffix959 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_3.l.r T5_8.l.r ([0, 4878803112697414, 5283818586582646, 6219807333322598, 6141076476145398, 1359, 5957019964182022, 6686425146093278, 21, 1427, 5485751003639558, 51545568034050046, 6343073217105782, 1359, 6194274125106806, 6993932045201262, 6739253608247038, 779127854058135262, 211780296997306366, 5, 167847999558209534, 176217567579013118, 5309940175286222, 195414834222731262, 6132099722072030, 1022567811731349326, 428295744545382398, 636599716350681086, 330232380825202686, 1707, 167729480078045182, 411877543859007486, 141468525018918910] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_8_3_8_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.l T5_8.l.l suffix992 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.l T5_8.l.l ([0, 4050587003432665094, 1431, 1439, 1431, 9, 3298477705512821046, 3299374235908866606, 1439, 4212997893262827526, 1431, 1431, 1431, 4141257241756090374, 1431, 3817631146194616622, 1431, 4545437303366619142, 4309988519444475926, 3708180248324461542, 1439, 9, 3851527655303631078, 9, 1439, 4608900861319630934, 1431, 4167943036933395214, 1431, 9, 1711, 3672996022263600134, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_8_3_8_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.l T5_8.l.r suffix1025 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.l T5_8.l.r ([0, 2450635494491628462, 842181917080856762, 1431, 5641408637389942, 2136161974514164882, 6355106586716594, 6274855818832926, 1431, 1315517283364456402, 1431, 5905308833868974, 1431, 1149856064939628570, 1431, 6591622688042054, 2594081320203335170, 1441159442839759386, 1707, 4721615513054886, 2261000524229801394, 743102174839900938, 5153537352187102, 5601456311094750, 1431, 1684353857161112034, 1431, 4853342386188142, 1711, 941260884953451234, 1707, 5825696662261350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_8_3_8_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.r T5_8.l.l suffix1057 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.r T5_8.l.l ([0, 1355, 1439, 224542818976767998, 7442853872094966, 1795861315503229010, 1439, 62783350904127358, 7715936255962718, 1435, 1431, 792629183841017702, 1355, 2408728959386150690, 1439, 801637405247073798, 8230241350741750, 2398273669202704802, 1439, 1191914813052157670, 349275929085067262, 2146512341154019754, 1439, 899625451851185950, 97479347877871614, 2948134627941734626, 1439, 1669586421401943542, 628868129571913726, 2615194393857308874, 1439, 1372837380791787110, 377080430315114494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_8_3_8_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.r T5_8.l.r suffix1090 = some suffix1120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_3.l.r T5_8.l.r ([0, 1359, 6432232052772262, 7021002863300198, 7021861671980254, 21, 21, 1359, 6687181424389630, 7328625684541150, 7021011847057046, 1439, 7030469322763670, 7557658883878494, 21, 5219229216938890, 5930390810758934, 6668583449661422, 21, 6528661686324902, 6379231804403326, 6994382253764414, 1707, 6158823058575278, 187093764381667326, 6703871386922958, 1439, 6616554592546550, 7284369880633310, 6976842118500158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1120
  | decide +kernel

theorem ok_root_8_3_8_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_3.l.l T5_8.l.l suffix1120 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_3.l.l T5_8.l.l ([0, 4446779685408022534, 1427, 1427, 1427, 4393053458222440454, 1431, 1427, 1427, 4537097779681918982, 1443, 4609497502266900686, 1427, 4492361176770043910, 1431, 4609946600857690238, 1431, 4608530498626801958, 4607752062052512134, 4608687677166678750, 4211504250779333778, 4608873880938901742, 1431, 4609163112350290566, 1431, 21, 4608279527119942110, 4609100848985174798, 4608352623454204954, 4609155132765749550, 1715, 4609532308090868414, 1715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_09
