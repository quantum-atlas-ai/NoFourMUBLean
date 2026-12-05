import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_10.v).add v.v) T1_0 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7258669550071638, 6644059453500758, 844943907004379038, 4580167891496930846, 4246901159062579930, 3985692406898509706, 4607365822910999034, 21, 4608639497262101674, 4448389661032767806, 0, 21, 0, 4611031102639014782, 4034002616166360698, 4610600764464775630, 4610199640775730290, 21, 0, 13, 3835070176921421738, 0, 0, 4611330504003458554, 4313705179536955370, 4611576381841963530, 4187402079420598386, 4610926403977188514, 4610608941989631650, 4439992271277922146, 4430799766045071554, 4610653681632789786, 4610155848274208634, 4610714854432070090, 0, 3574468328272947482, 4006567602339961042, 3362148235523647970, 4448619654696426146, 3943051014325209474, 4312979501686405994, 0, 0, 2714213294402444226, 1052235198806105846, 844639659328806542] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add v.v) T1_0 T2_10 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix46 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix48 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix51 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix52 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([4607540852495870410, 4400023409550321306] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix54 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([3860251983573200182, 4608416569236572546, 4608618657258619878, 3897946895139897350, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

noncomputable def run_root_1_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_7.v).add v.v) T1_0 T2_10 T3_1 T4_7 v

theorem ok_root_1_7_0 : run_root_1_7 T5_0 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_7_1 : run_root_1_7 T5_1 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_7_2 : run_root_1_7 T5_2 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_7_3 : run_root_1_7 T5_3 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_7_4 : run_root_1_7 T5_4 suffix59 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_4 ([4609788836940186642] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_7_5 : run_root_1_7 T5_5 suffix60 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_5 ([0, 4611032325950120022, 4178181433553715206, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_7_6 : run_root_1_7 T5_6 suffix64 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_6 ([0, 4295256422966255622, 4430222626788409854, 0, 4610600231444059650, 4610662121730081922, 21, 4610402560187962578, 1, 4610455663054824158, 21, 4610438010554893070, 0, 4610190792925013362, 4610481115064374994, 13, 4610173492771783614, 4610551758518895962, 4502280220305499778, 4610525301344396682, 4430134665194956490, 4609979987583444026, 4609847642641581394, 4610270275413374378, 4610129134416238242, 4609936342172189174, 4609751177793823526, 4610305777537811358, 0, 4609707240005228082, 947, 947, 947, 4609610620534334714, 947, 947, 947, 1287, 1287, 1287, 1287, 4609522668286211426, 947, 947, 947, 4609382111371215830, 947, 947, 947, 4609496237057525106, 13, 31, 4609680774383154898, 4609346875451188214, 4609285156846650458, 4609637094607848754, 947, 4610217404248720850, 4519951571455493858, 4610244136016397286, 3924882683196253298, 4142358975102361606, 0, 4610802867808772726, 2561805198800450346, 4610582158205903890, 4267337521569923078, 4439266354211225606, 0, 947, 947, 4168540203719147526, 947, 3295654597971931554, 1287, 1, 4609039158744670606, 947, 947, 1, 947, 3597044182922817542, 1287, 3564354733435199494, 3397466392082391046, 2335470872987344902, 4610394206301429766, 0, 3556001737313612286, 3168524850654344030, 4610926107164639606, 4041567409398609434, 4412680393713786886, 0, 0, 21, 4610139326273224934, 21, 4610060101164089630, 0, 4609681281470612166, 4609522582605218806, 4609971543585223746, 4609804040057853266, 1, 4609347038920352014, 4609936732925952398, 0, 4609302946584216682, 4609267633405060306, 31, 947, 4609092063950258822, 4609039141430354686, 31, 947, 31, 4609223609998730458, 31, 31, 4609039244442518174, 4608977525829591830, 31, 4609241339590239282, 31, 4609012753100809166, 31, 31, 1, 4608696360409358726, 31, 947, 31, 4608951146115146710, 31, 31, 4590611567385969062, 31, 31, 4609857108401300594, 4609663208030094730, 4609804726988890582, 4608620921559564766, 4609593685587219142, 4609391053518132182, 4429327062047023110, 4609154010263740486, 21, 4609153490278892554, 4492157494366928902, 4608846104033386654, 3655429745721540614, 0, 1, 0, 1, 1, 947, 947, 1, 947, 4608977985466834990, 4608801887714099334, 1, 3072864592274653190, 1, 1, 947, 1, 31, 4122070660193050630, 1, 1, 3889097682540617734, 3843665613396656134, 2361833047494475782, 3370568360216698886, 1, 3424338876886810630, 4367138657256046598, 0, 4609743076869136942, 4609390804003914606, 4608617345401610518, 3844572064981950470, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_1_7_7 : run_root_1_7 T5_7 suffix250 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_7 ([0, 0, 13, 13, 13, 0, 947, 947, 947, 715, 715, 947, 947, 715, 715, 947, 715, 13, 4204382938384123578, 13, 0, 1989407980046513546, 0, 947, 947, 947, 1287, 947, 947, 947, 947, 947, 947, 947, 2389666165791126302, 2847398128509624510, 3001464441824413106, 898303837637373958, 42135977359045826, 0, 1287, 1767856375396858034, 0, 4546586141734749818, 13, 4609073853532586606, 0, 4609241116310537522, 715, 715, 715, 947, 4608924483117663214, 715, 715, 715, 715, 4608924594719753102, 715, 715, 4608977439913255994, 715, 715, 4545610660995023414, 4482516182667535070, 715, 715, 715, 715, 715, 715, 4104749593505924618, 4447331027988522706, 4609161616483247210, 4077490501129651858, 4609179543768433930, 4554924838473565778, 4599759332330430854, 4149135254874711046, 4608906796173903186, 4608370655851463174, 4166758175705343122, 2306436771261647122, 0, 3591190995324526598, 2919635333784814286, 1478802271674765318, 419906706747683374, 3815930978852593670, 3117340555389920134, 1505445714748706822, 3225960453954289670, 2838056926828085566, 1856858452919513094, 896813652181446662, 3324586629895225350, 2918646705327948286, 0, 2162718223415424466, 2252289744898659326, 3833042754301064850, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_1_7_8 : run_root_1_7 T5_8 suffix352 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_7_9 : run_root_1_7 T5_9 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_7_10 : run_root_1_7 T5_10 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_7_11 : run_root_1_7 T5_11 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix59 = some suffix353 := by
  have h12 : allH [] run_root_1_7 suffix353 = some suffix353 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_8.v).add v.v) T1_0 T2_10 T3_1 T4_8 v

theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix353 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix353 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_5 ([0, 4611252416310207382, 4611006418421613022] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.l suffix357 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.l ([4259892510007670198] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.r suffix358 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.r ([0, 4610872609277155466, 4385446114251102530, 4611382884933483146, 4458066657445206842, 4611127970374760354, 4484885945422682338, 4386502416607689338, 4215365141300788218, 4610881319261345978, 13, 4611119122478131170, 4421729997330557218, 9, 4260401059921415262, 4610644151754168146, 4610524983834884162, 4611110412707256634, 4611030810001521194, 4386502597216129646, 0, 947, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 1287, 947, 1287, 947, 947, 947, 31, 947, 31, 947, 947, 947, 947, 947, 31, 947, 31, 947, 31, 947, 31, 947, 4611559313331714226, 0, 947, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 1287, 1287, 1287, 947, 1287, 947, 947, 947, 947, 947, 947, 947, 947, 947, 31, 947, 4575477001078447470, 947, 31, 947, 1287, 947, 4610617668801501074, 4538370589673314434, 4611127910119061906, 4592981132396059274, 4610802721351640618, 0, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 31, 1287, 31, 31, 31, 1287, 31, 1287, 31, 4609944502118750274, 31, 1287, 31, 1287, 31, 1287, 4611594437155141938, 4611620198478027522] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.l suffix479 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.l ([4368189856972556218] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.r suffix480 = some suffix481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.r ([2679638690331040954] ++ tail) = some tail from by
      intro tail
      rfl) suffix481
  | decide +kernel

theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.l suffix481 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.l ([4611551534526636486] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.r suffix482 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.r ([0, 4332459594926630386, 2224774445824038250, 3165579411862374818, 2580093765039196970, 891157275286410946, 962757438126893658, 4386476358840739442, 4035221310549141658, 9, 2651922677838580498, 4611559893480342014, 0, 947, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 1287, 947, 1287, 1287, 1287, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 947, 947, 3065502441063055366, 947, 1287, 947, 3512699673747269562, 0, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 1287, 947, 1287, 947, 1287, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1287, 947, 1287, 947, 1287, 947, 2463010466007146502, 386702264250659030, 1868271260067653378, 656600998058387602, 4611480676642505438, 0, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 3309659501465651274, 0, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 2553047265055879422, 773686178833494718, 9, 1007648496434473234] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.l suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.r suffix617 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.r ([0, 9, 2336767830312864586, 1025772674307680930, 9, 2372576725006445378, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.l suffix624 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.l ([4611287067771315370] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.r suffix625 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.r ([0, 4610608795189577674, 4448219432121182394, 4611136637186693610, 4502821178700634826, 4610793864852498058, 4051102218844108706, 9, 4611540990322396034] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.l suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.r suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.r ([3674125057495189978] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.l suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.l ([4178704670197507046] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.r suffix636 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.r ([0, 4611392663770301390, 4611365489462314322, 9, 2813911587065276946, 1363300745212684626] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.l suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.r suffix642 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.l suffix643 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.l ([0, 4610473220846990650, 4610847080007882522, 4610574732206404390, 4611084913377555890, 21, 4610847011028612970, 4610535098013557614, 4611102462240921122, 4610112877805261782, 4610482304643749314, 4610139661171355934, 4610610217108403126, 21, 21, 4609998889164128598, 4610535415681438730] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_1_8_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l ([4610332191510599154] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_1_8_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r ([4610182280190244578] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_1_8_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l ([4610750031111419850] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_1_8_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r ([4610635312744683698] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_1_8_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l ([4610496103305879746] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_1_8_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r suffix666 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r ([0, 31, 31, 31, 31, 31, 947, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_1_8_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l suffix699 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l ([4436043730474984198] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_1_8_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r suffix700 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r ([0, 31, 31, 31, 947, 31, 947, 947, 947, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_1_8_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l suffix733 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l ([4610244144538662450] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_1_8_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r ([4610059031708292906] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_8_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l ([4610714760613746722] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_1_8_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r ([4610560434100558098] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_1_8_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l suffix737 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_1_8_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r suffix770 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_1_8_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l suffix803 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_1_8_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r suffix835 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_1_8_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l ([4609945503131096194] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_1_8_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r ([4609751667167622506] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_1_8_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l suffix870 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l ([4610341326821799506] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_1_8_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r ([4610191471327614754] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_1_8_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l ([4519444154645282822] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_1_8_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r suffix873 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_8_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l suffix906 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_1_8_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r suffix938 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_1_8_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l suffix971 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l ([4609778312855524530] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_1_8_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r suffix972 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r ([4609540483579794858] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_1_8_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l suffix973 = some suffix974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l ([4610218108354311834] ++ tail) = some tail from by
      intro tail
      rfl) suffix974
  | decide +kernel

theorem ok_root_1_8_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r suffix974 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r ([4610024259543676794] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_1_8_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l suffix975 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_1_8_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r suffix999 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_1_8_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l suffix1032 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_1_8_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r suffix1065 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.r suffix660 = some suffix1098 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.r suffix661 = some suffix1098
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_1_8_6_b17_b0
            · exact ok_root_1_8_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_1_8_6_b17_b2
            · exact ok_root_1_8_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_1_8_6_b17_b4
            · exact ok_root_1_8_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
            · exact ok_root_1_8_6_b17_b6
            · exact ok_root_1_8_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
            · exact ok_root_1_8_6_b17_b8
            · exact ok_root_1_8_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_1_8_6_b17_b10
            · exact ok_root_1_8_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
            · exact ok_root_1_8_6_b17_b12
            · exact ok_root_1_8_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_1_8_6_b17_b14
            · exact ok_root_1_8_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
            · exact ok_root_1_8_6_b17_b16
            · exact ok_root_1_8_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_1_8_6_b17_b18
            · exact ok_root_1_8_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_1_8_6_b17_b20
            · exact ok_root_1_8_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
            · exact ok_root_1_8_6_b17_b22
            · exact ok_root_1_8_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
            · exact ok_root_1_8_6_b17_b24
            · exact ok_root_1_8_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
            · exact ok_root_1_8_6_b17_b26
            · exact ok_root_1_8_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_1_8_6_b17_b28
            · exact ok_root_1_8_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_1_8_6_b17_b30
            · exact ok_root_1_8_6_b17_b31

theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.l suffix1098 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.l ([4611261358565488066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.r suffix1099 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.r ([0, 4566118740411816338, 4557075996158728826, 4278037828794850186, 4530618030228658514, 0, 4332151006356839694, 947, 4152262184849645086, 4134291629341154966, 3755998537494912478, 947, 3409203988548582990, 3256063983262236318, 4386334827511553422, 4395341863599480302, 4089264549285445214, 4044228449957715630, 3665926570591608326, 947, 9, 3147880908196716142, 4430896041612549050, 4439903094871956494, 4232984016925498566, 4233019072440180014, 1415, 947, 3755998597683084734, 3611883358050934318, 31, 31, 4269153448152276294, 4269179699000778158, 31, 31, 3638905041597136366, 3512804183302962782, 3801034941756988462, 4611216188721306138, 4611145425020492570, 4530564553557154998, 4467567609197885954, 4314444848238721962, 9, 3566592768758078542, 4511618436404615194, 4520537387134097626, 5, 4214495145497729538, 3926557775122928762, 0, 31, 1415, 4322704286510226290, 4331728949118770122, 31, 1415, 1415, 1415, 31, 31, 4376852931924728786, 4376861590603963438, 31, 31, 31, 1415, 31, 187, 4421422976423959066, 187, 31, 31, 1415, 187, 31, 31, 31, 187, 31, 31, 31, 31, 4296088171705276730, 4143009558681360986, 4610697511982782594, 4610560837743212890, 4475915068285917706, 4457847605581322970, 4520157301827184130, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 4584661457265785418, 4395510006645062594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_6.l suffix1225 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_6.l ([0, 4331484166426648582, 4521611767227314910, 4457628901721145350, 4386424621664404454, 1, 4511830907549032454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_1_8_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.l suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.l ([3462127233863831558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
