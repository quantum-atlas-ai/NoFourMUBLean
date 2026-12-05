import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_9.v).add v.v) T1_0 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([43735526289670142, 7135524088549318, 1498159366968627014, 1227653118106185686, 3994700181821122098, 3985878091622752262, 3771793887168020486, 0, 0, 0, 4611155136915182078, 0, 4610952067602559286, 4106205346380530850, 4611075427321312110, 4313626015852754322, 4610863943292002630, 4006928242305361178, 4611057645871952758, 4169308517348451850, 4610943194509677454, 4610838349430182326, 4610643972527289334, 0, 3452783178066462522, 3511461914625697706, 13, 3511321176944650226, 3889905021202667154, 3146380074020071562, 3871547574856009498, 3263200985313994970, 0, 4052274921684866722, 0, 4331816739558922034, 4611277891181958626, 4530106660504803186, 4259917895053613378, 3998181708733093474, 4448832182554727626, 4439683563331262026, 3899102782564603962, 0, 3682875777328306306, 3655709043710838986, 3935130434014287826, 3200625579855198538, 5, 4124127385912416322, 3344485680965290378, 3835972600593389930, 3565575479052417746, 0, 0, 0, 1016311671813054030, 709768319346941862] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add v.v) T1_0 T2_9 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix60 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 1336021756989730814, 845322765649489918, 2425425900898488062, 2056385818068217430, 1453221368124260350, 719464272065966078, 2515542011081273342, 1975505742603005726, 97875589328621566, 1443905304887595006, 421959382684024830, 2226890698580426750, 1524847812666785790, 988585561714561022, 0, 8124203766845246, 1516393667368005110, 21, 746330907461644182, 665143802768420862, 43418746372108286] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix83 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([4318956603070181046, 0, 3163594027205012830, 2785661094354349214, 2650262834329619790, 3270924427260968958, 2731195686947069910, 2415214118179483646, 0, 2515673815105760250, 2245369876449676430, 1614478901086384086] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix95 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([4409028458129279826] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix96 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([3688454754929206834] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix97 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([21, 4607339145137242158] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix99 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([4302928217710247942, 1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

noncomputable def run_root_1_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_7.v).add v.v) T1_0 T2_9 T3_1 T4_7 v

theorem ok_root_1_7_0 : run_root_1_7 T5_0 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_7_1 : run_root_1_7 T5_1 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_7_2 : run_root_1_7 T5_2 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_7_3 : run_root_1_7 T5_3 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_7_4 : run_root_1_7 T5_4 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_7_5 : run_root_1_7 T5_5 suffix103 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_5 ([0, 4610961992026644550] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_1_7_6 : run_root_1_7 T5_6 suffix105 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_6 ([0, 1, 4574878783723855878, 4611049455528783974, 0, 4610472207763134250, 4610652613628319074, 4610120622256395458, 4610420109851653426, 4610349354736629258, 4610472697771242350, 3156096865789722630, 4232241311532081158, 4511538108987728166, 4610996571227750630, 0, 4610270155447817538, 13, 4610525301880485522, 4556376192651556706, 4610279217862583126, 4610181988632052802, 4610617901291705570, 4610564592442881490, 4610226080443258202, 13, 4610498801848555186, 4448201840564000658, 4610226355321365390, 4610102737820157074, 4610582630894621986, 4592466562204571178, 4610138506315756550, 4610041362896491778, 4610376026248754530, 4610287678956074562, 1, 4610006444997182078, 4610446687059350302, 4610367050052596734, 4610059246951691298, 4609953298862052650, 4610331942637499778, 4610217198492587634, 4610033176571773382, 4609883205147034326, 4610376232306955110, 3341235523991343278, 3628495216297754630, 3881071152564355078, 0, 4610970131476095294, 4611197962848248126, 4610155763738435870, 4610882093018563054, 2202256332704535110, 2273268854269239302, 1, 1, 3988932634416259078, 4123363225601105926, 4304202457683566598, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 2263545211905613830, 4223484792912384006, 1, 4024644763488387078, 4178207496052457478, 0, 4609830617667703710, 4610182821708329994, 4610076907986810098, 4609743017775120470, 4610200770481836302, 4610068429939782102, 4609822096293352110, 4609680998178767822, 4610085970154050602, 4609953668161852706, 1, 4609549417804300478, 4610077539209060694, 3457164744948215814, 4609804615918629750, 4465566768090333190, 4609778463686775462, 4609619820655956910, 1, 4591438739037921286, 0, 3501964045527556102, 1, 3627906402332057606, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_1_7_7 : run_root_1_7 T5_7 suffix218 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_7 ([0, 3475406729542067498, 0, 4465890784424343002, 4466110686497986290, 13, 4403192233437516962, 3664294031285077618, 2470919294710433834, 1580416221099835430, 7776072472172282, 3574266018834269626, 0, 13, 13, 4069837899448870706, 13, 13, 13, 13, 4393956335348905786, 13, 4510777247402238926, 4394017908230952282, 3781246883949020914, 13, 4303769993508525946, 13, 4447568522827392082, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 947, 947, 947, 947, 3799111748759816026, 1339860479768058482, 3407861531661549750, 0, 3381143398543819922, 1589440821696455786, 13, 151769947960242630, 3889122830920343558, 3592562305476190214, 2299518841667462062, 763741215332413446, 4186157795640336390, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 2749579522325619874, 844577292959748102, 6467854505096314, 800075037275240386, 0, 4610076564640994714, 4321678839450941114, 4610103108084429270, 4024370947461088230, 2542959296989955858, 2128893753248055302, 151557795168326714, 0, 4609715847719441594, 4609962129482175986, 4285526897029150482, 4609548988659769710, 4609909525134078678, 4141270972002149570, 4609548636052841722, 4609812501386540594, 4222326968589281122, 4609320212881637886, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 947, 947, 947, 715, 947, 4609065349303768194, 947, 947, 947, 947, 947, 947, 4609039055497249842, 4609012529812792474, 715, 715, 947, 4500600975690941102, 947, 715, 4141033477339751794, 4609654695983174786, 9, 4537395196011241622, 4032727923027157750, 4609443503851500746, 4609258330874836466, 4591130425204908302, 4122491940649804670, 0, 3483490339641730706, 3582367221161854754, 3653888717776225650, 0, 3181988286686060550, 2425022574945108342, 1434346705870983174, 6310075052200134, 3582254336604028934, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1, 947, 947, 947, 947, 2712900914102493726, 1479136454489903110, 150047039709770030, 3010456269222969350, 2541668328966463494, 3136275515177172998, 2730423586101256326, 1, 906370461103468550, 0, 1442903544514454634, 1856882638878377242, 2054580039347790654] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_1_7_8 : run_root_1_7 T5_8 suffix413 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_1_7_9 : run_root_1_7 T5_9 suffix414 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_9 ([6994752640084594] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_7_10 : run_root_1_7 T5_10 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_7_11 : run_root_1_7 T5_11 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix103 = some suffix415 := by
  have h12 : allH [] run_root_1_7 suffix415 = some suffix415 := rfl
  have h11 := prepend (f := run_root_1_7) ok_root_1_7_11 h12
  have h10 := prepend (f := run_root_1_7) ok_root_1_7_10 h11
  have h9 := prepend (f := run_root_1_7) ok_root_1_7_9 h10
  have h8 := prepend (f := run_root_1_7) ok_root_1_7_8 h9
  have h7 := prepend (f := run_root_1_7) ok_root_1_7_7 h8
  have h6 := prepend (f := run_root_1_7) ok_root_1_7_6 h7
  have h5 := prepend (f := run_root_1_7) ok_root_1_7_5 h6
  have h4 := prepend (f := run_root_1_7) ok_root_1_7_4 h5
  have h3 := prepend (f := run_root_1_7) ok_root_1_7_3 h4
  have h2 := prepend (f := run_root_1_7) ok_root_1_7_2 h3
  have h1 := prepend (f := run_root_1_7) ok_root_1_7_1 h2
  have h0 := prepend (f := run_root_1_7) ok_root_1_7_0 h1
  exact h0

noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add v.v) T1_0 T2_9 T3_1 T4_8 v

theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix415 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.l suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.l ([4611243218036863870] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.r suffix418 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.r ([0, 4610652871074133898, 4611040027957499274] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.l suffix421 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.r suffix421 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.l suffix421 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.r suffix421 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.l suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.r suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.l suffix422 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.l ([0, 4610934645759375258, 4611110867898644090, 4610741432872048202, 4610758930426394218, 4611110833706096690, 4610899972589237450, 4611392604519855938] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.r suffix430 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.r ([0, 4610846436064827426, 4610793230219729138, 17, 4611206680632825914, 4610863916439296082, 4493620466363783450, 4611321415633943090, 4575239412769880850, 4611119251842561882, 4566073884201916562, 17, 4206358028255509386, 4610679551142655730, 4610617583539099586, 4529922740836112546, 4547936744359598450, 4610899719563441450, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4611471524874966978, 4494518208279091490, 4610670643254843170, 4610573482722818042, 4611075331649034474, 4611030947641571786, 4610873236610749826, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4611515410549037106, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.l suffix527 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.r suffix527 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.r ([0, 4404182289781627730, 3873092274087140298] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.l suffix530 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.l ([4602676311814979654] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.r suffix531 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.r ([0, 17, 4278416459930109290, 1963566239240955238, 17, 270197341786862962, 4575654405781327982, 3755998973221028310, 17, 557829877285507078, 4611630322785730878, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 3602877211156236034, 0, 947, 947, 947, 947, 947, 947, 947, 947, 2435847993931857926, 413811668980199430, 242604298623571922] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.l suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.r suffix584 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.l suffix586 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.r suffix586 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.r ([0, 4610446481026020906, 4610679869691654942, 4610191755403408562] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.l suffix590 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.r suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_1_8_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.r suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_1_8_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.l suffix592 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_1_8_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.r suffix592 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_1_8_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.l suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.l ([4611058852321300910] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_1_8_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.r suffix593 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.r ([0, 4610473118170043810, 4610384805228697202, 4466591146356774746, 4484570034227648530, 4610600992189657886, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4611093598472000914, 0, 947, 947, 947, 947, 947, 947, 567, 947, 947, 947, 947, 567, 947, 947, 947, 567, 4610411442355975626, 4610296732562405034, 4610776522654021514, 4610705801907091546, 3827635381031100422, 0, 947, 947, 947, 947, 947, 947, 947, 947, 31, 947, 31, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 31, 947, 31, 947, 31, 947, 31, 947, 4611084707663427066, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 31, 947, 947, 947, 31, 947, 947, 947, 4610209549230748730, 4610094895250773250, 5, 4448229302684620482, 4610253933523775734, 4610112887103951230, 4610680526301352814, 0, 4609962859051554594, 4609989307393079042, 947, 5, 567, 4610015957749159202, 947, 567, 4609628771056965106, 4609954140234299234, 4609461984919319366, 4609980807812142458, 4610095105490441306, 4609945267146765626, 4610446957373060642, 4610332311987214050, 4610104322549322054, 0, 4609356092458882130, 947, 947, 947, 947, 947, 947, 947, 31, 947, 31, 31, 31, 947, 31, 947, 1, 4609013143942542206, 4609338633408320610, 4609276953433330866, 1, 1, 4608960659593261502, 31, 4608933949065802630, 31, 4609215346439279810, 31, 4455460143560425710, 31, 4608872647131894254, 4610601275405652934, 0, 1415, 947, 1415, 947, 947, 947, 1415, 947, 31, 947, 1415, 947, 31, 947, 1415, 947, 4609637618622518730, 4609584739052303882, 1415, 4609927691817359226, 1415, 4609400343523586966, 1415, 1415, 31, 4609531919552960026, 1415, 1415, 31, 1415, 1415, 1415] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_1_8_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.l ([4421987081270597002] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_1_8_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.r suffix810 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.r ([0, 5, 4052893465959209266, 4349743871815588114, 4340727575929166290, 4413313463053457570, 4242273137896462826, 3900114159706102682, 5, 4088438796394174210, 5, 4295300454641834098, 4412812369978201738, 0, 1415, 4430438825826720306, 5, 1415, 567, 4007839529208650790, 1415, 1415, 5, 4286605086513175418, 1415, 947, 1415, 1415, 5, 5, 1415, 1415, 5, 1415, 187, 5, 5, 1415, 1415, 1415, 1415, 3953621043511302514] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_1_8_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.l suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.l ([3917232397532749830] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_1_8_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.r suffix853 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.r ([0, 3881018694202277894, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 0, 947, 947, 947, 947, 947, 1489093918773288966, 4007101814088802310, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4071251830821991094, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1, 1443952489441300486, 8321031579570878, 3227236178807431174, 3246090827060142086, 1, 0, 947, 947, 947, 947, 947, 947, 947, 947, 1, 1, 3563739394007236614, 3926178230529253382, 0, 947, 947, 1415, 947, 1, 947, 947, 947, 947, 1415, 947, 1848784003795804166, 947, 1415, 947, 1, 3663293617580580870, 1415, 1415, 1, 1096604173634441222, 1415, 947, 1415, 1415, 1, 1857034645232582662, 1415, 1415, 1, 998167061726359558] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_1_8_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.l suffix987 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_1_8_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.r suffix987 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.r ([0, 3427237143432247218, 0, 947, 947, 947, 947, 1415, 947, 2355107332076309854, 1318928561903618842, 947, 17, 350629159978764370, 3012906520100279238, 3981180216164160398, 0, 947, 332755413058095346, 1415, 947, 1415, 1415, 1415, 947, 1415, 1415, 188029679199933270, 1415, 1415, 1415, 1415, 1415, 1415, 1415, 2805740644046985498, 152374715706610598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_1_8_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_6.v) T1_0 T2_9 T3_1 T4_8 T5_6 suffix416 = some suffix1024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_1 T4_8 T5_6 suffix417 = some suffix1024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_1_8_6_b0
            · exact ok_root_1_8_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_8_6_b2
            · exact ok_root_1_8_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_8_6_b4
            · exact ok_root_1_8_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_1_8_6_b6
            · exact ok_root_1_8_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_1_8_6_b8
            · exact ok_root_1_8_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_1_8_6_b10
            · exact ok_root_1_8_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix531)
            · exact ok_root_1_8_6_b12
            · exact ok_root_1_8_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_1_8_6_b14
            · exact ok_root_1_8_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_1_8_6_b16
            · exact ok_root_1_8_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_1_8_6_b18
            · exact ok_root_1_8_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_1_8_6_b20
            · exact ok_root_1_8_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_1_8_6_b22
            · exact ok_root_1_8_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_1_8_6_b24
            · exact ok_root_1_8_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_1_8_6_b26
            · exact ok_root_1_8_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_1_8_6_b28
            · exact ok_root_1_8_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_1_8_6_b30
            · exact ok_root_1_8_6_b31

theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.l suffix1025 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.l ([0, 4484459336177072226, 4214625988640208642, 3326999047772940418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.r suffix1029 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.r ([2020796826518415674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.l suffix1030 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.r suffix1030 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.l suffix1030 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.l ([0, 1598774743893246758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.r suffix1032 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.r ([7460704863742162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.l suffix1033 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.r suffix1033 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.l suffix1033 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.l ([0, 13, 3908214087549376850, 13, 3908073349935376786, 13, 3746779391016615110, 4412296188922419354, 3997718732683974954, 4457793979534137938, 3980086963776068258, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 936744379402197186, 1589767573951821938, 3201456809073040338, 4313102647810554058, 13, 4349593239142414970, 3925933816992783042, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 715, 947, 715, 947, 715, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 947, 715, 715, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 947, 947, 947, 947, 947, 0, 947, 947, 947, 947, 947, 715, 715, 947, 715, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.r suffix1166 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.r ([0, 13, 13, 2705431929621580910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.l suffix1170 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.l ([0, 4404225789344619630, 3476775180545097030, 2967867993315147542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.r suffix1174 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.l suffix1174 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.l ([0, 2040126728770054474, 2490486287419533890, 1098091065131060358, 1436513530833579406, 1197954182518302014, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 8484200071067706, 0, 855680804756256874, 7427134309315922, 6987054964733858, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1125896867909300930, 265708575144100982, 0, 947, 947, 947, 947, 580961257086805858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.r suffix1293 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.r ([0, 7231679960840690, 7099021465598842, 7504872931765454, 6679080073378042, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.l suffix1299 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.l ([0, 1436250249338195150, 233762803501428446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.r suffix1302 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.r ([256701869137423654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.l suffix1303 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.l ([0, 4610384453330671370, 4294947512479315970, 4340393050405607586, 4295347734321346970, 1450156227468301202, 3745684280304236042, 1427638542054413846, 3336731924675983698, 4610085807376668050, 4609970934500177538, 4304052378958567242, 4294991939570243618, 4610174086797365478, 1300350139689632870, 4151268937859863658, 675466959722677598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.r suffix1320 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.r ([602427939888437534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.l suffix1321 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.r suffix1322 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.r ([1008142744079981418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
