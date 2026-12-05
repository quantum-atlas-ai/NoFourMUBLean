import MUB6Joint.FirstArithmetic.Parts.Slab11_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_4.v).add v.v) T1_11 T2_4 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add v.v) T1_11 T2_4 T3_0 v L5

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

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 13, 13, 0, 0, 13, 13, 13, 13, 0, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 21, 13, 13, 21, 4186720381926926602, 13, 4087614801921378434, 21, 2795503921507682634, 0, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 3925423642358212770, 3970512415609194450, 4610155512022918722, 3727309239345084378, 13, 4547175477503300794, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

noncomputable def run_root_0_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_5.v).add v.v) T1_11 T2_4 T3_0 T4_5 v

theorem ok_root_0_5_0 : run_root_0_5 T5_0 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_5_1 : run_root_0_5 T5_1 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_5_2 : run_root_0_5 T5_2 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_5_3 : run_root_0_5 T5_3 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_5_4 : run_root_0_5 T5_4 suffix51 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_4 ([0, 4014633619499608402, 4608181169854323090, 13, 3490295426938694626, 2303309995582476286, 4609372885298641170, 13, 4608286464773422094, 13, 4159162224223922146, 13, 4347249081184037298] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_0_5_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_5.l T5_5.l suffix65 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_5.l T5_5.l ([0, 13, 13, 13, 4608466664380598058, 13, 13, 13, 13, 13, 3663643119835523498, 4375106307500107754, 13, 13, 13, 13, 13, 13, 13, 4464712107360962314, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_0_5_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_5.l T5_5.r suffix88 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_5.l T5_5.r ([0, 13, 4608643204213228898, 13, 13, 4276167852641552362, 21, 21, 21, 13, 4402136700820989922, 21, 13, 4608862986204210498, 21, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_0_5_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_5.r T5_5.l suffix105 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_5.r T5_5.l ([0, 4608304993376486570, 3842111450312935946, 4607926340365264514, 4607751685633049462, 4356995153102837930, 4609127075546564082, 4609084001436582902, 3807318503591406154, 4608871550594869162, 4572385727635224722, 4608670387337012586, 4608581863993099490, 4004786394086918498, 4608277994889471690, 4608041595652949146] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_0_5_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_5.r T5_5.r suffix121 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_5.r T5_5.r ([0, 4608556115278586614, 4608313913298560146, 21, 4608200586366755286, 21, 21, 4609004015473223138, 21, 4608837847592256446, 21, 4608723052000330574, 4608485209428845858, 21, 4608288203649221406] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_0_5_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_5.l T5_5.l suffix136 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_5.l T5_5.l ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_0_5_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_5.l T5_5.r suffix143 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_5.l T5_5.r ([0, 13, 13, 21, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_0_5_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_5.r T5_5.l suffix148 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_5.r T5_5.l ([0, 3440860074667715586, 4607363158316271690, 3188554595972237602, 0, 4039735663253369390, 17, 3859591420267713518, 2936353969920549962, 3985692948668911934, 3332669878378792386, 4607268149026316814, 3472282669644112382, 4373451289123094534, 3143518384447948730, 4400023091866178578, 3242598607192835234, 4535132042893852910, 4102785946266718942, 17, 17, 9, 4057750362200748590, 17, 4075763021172795770, 2747202149730724370, 0, 17, 17, 17, 3805548722854728446, 17, 17, 17, 17, 17, 4165835764996068778, 3071461546135397994, 4255908590867510022, 17, 17, 17, 4048742870343160970, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3527752278836333474, 4608484273167690050, 4436252693329886098, 0, 4264914112521201362, 4608094689292682166, 4346139232873636190, 4608174824951447798, 3814553848499530106, 4607830479875147066, 3940656257511113986, 4607786255359211378, 3634410838446228994, 4607364725543477990, 4607462358831964254, 3449762961368737746, 4544138090887984258, 3562353939958023418, 4607198183807672790, 4608730830751205674, 21, 4608820814878520346, 21, 4203072320238906202, 21, 4608235195757147866, 21, 4607372083882837786, 21, 4607497020269666958, 21, 4327963784882424210, 21, 4418037405360203082, 21, 3450553368276331830, 4607899452905654946, 2792237171847085530, 0, 3517316255448009442, 4607548807103788674, 4607663363283916602, 2731, 17, 4607258475644778378, 2735, 4607421569593952086, 17, 17, 17, 4382009174208344990, 17, 17, 17, 17, 3914573662873103486, 4608379814161336242, 4607601395612977482, 21, 3851136239678647678, 4608111503008024714, 2735, 2731, 3976683030725073650, 4607715735277483754, 4039734787113027434, 4607707858432951418, 17, 4607469380038907858, 17, 4607461473121219962, 13, 13, 4138813477128906986, 4607522565850867226, 17, 17, 17, 4382008530231052130] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_0_5_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_5.r T5_5.r suffix279 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_5.r T5_5.r ([0, 4607970758053537274, 4608353778505942090, 4607716886881764102, 4608165753469469030, 4607478352594339610, 4589174997300085778, 4607752585819890286, 4111793385611453666, 4608739969222428474, 21, 4608450844975785202, 21, 4608344299303217234, 4608652544416941778, 0, 4608121059494855906, 21, 21, 21, 4607945103081919906, 21, 4607963322442007502, 21, 4607610929351504986, 21, 4607637944796230270, 21, 17, 21, 4607479537628042078, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608216722248910506, 21, 4607883557390926970, 21, 13, 4607452686020363674, 4607778433176151082] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_5_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_5.l T5_5.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_5.l T5_5.l ([4284832004830234578] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_0_5_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_5.l T5_5.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_5.l T5_5.r ([4356942375443162890] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_0_5_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_5.r T5_5.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_5.r T5_5.l ([4608216989081429618] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_0_5_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_5.r T5_5.r suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_5.r T5_5.r ([4608234680118920538] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_5_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_5.l T5_5.l suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_5.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_5_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_5.l T5_5.r suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_5_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_5.r T5_5.l suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_5.r T5_5.l ([4607302586098386914] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_0_5_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_5.r T5_5.r suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_5.r T5_5.r ([4508109345743071074] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_0_5_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_5.l T5_5.l suffix341 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_5.l T5_5.l ([0, 13, 13, 3781176514504411578, 4366591689143986250, 13, 13, 13, 13, 13, 13, 13, 4258320580293322634, 13, 13, 13, 13, 13, 13, 4024669961284880834, 4520030735563098250, 13, 13, 13, 13, 13, 13, 4285781982414833618, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_0_5_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_5.l T5_5.r suffix373 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_5.l T5_5.r ([0, 21, 21, 21, 21, 13, 21, 21, 4258390948501112698, 21, 4609601565632898530, 21, 13, 4312284610523637674, 21, 21, 21, 21, 21, 21, 21, 21, 4276801170894456746, 21, 21, 21, 13, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_5_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_5.r T5_5.l suffix403 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_5.r T5_5.l ([0, 4483799629548591402, 4609698692416505570, 4609593942592918890, 3997103006172703298, 4609504757262305346, 4609434801810733370, 4609321022990091946, 4249286993626773530, 4609443537175963074, 3906705558293006706, 4609179241884272498, 4608871757477935082, 4608933952107324850, 21, 4321722818787957282, 21, 21, 4375968324891900018, 4609971216538904194, 4051339715487844706, 4609733326706190290, 4609636982661437522, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_0_5_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_5.r T5_5.r suffix427 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_5.r T5_5.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_0_5_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_5.l T5_5.l suffix450 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_5.l T5_5.l ([0, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_0_5_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_5.l T5_5.r suffix458 = some suffix459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_5.l T5_5.r ([4000745028161449146] ++ tail) = some tail from by
      intro tail
      rfl) suffix459
  | decide +kernel

theorem ok_root_0_5_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_5.r T5_5.l suffix459 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_5.r T5_5.l ([0, 3753627151083572018, 4528184713828731266, 4608880312800705370, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 5, 21, 21, 5, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 4590839284090710698, 4608040311347690862, 0, 3996742365243862230, 21, 21, 21, 3951345728888253846, 21, 4608599368677329926, 21, 4022937130667297714, 21, 21, 21, 3950584867286994046, 21, 4607539431432776282, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 13, 4608251383644498362, 4608520419561785106, 13, 13, 4607486174835821394, 4608049922823039026, 4078273351994698442, 4609671736480917890, 4609549055696525970, 21, 4609407870560045666, 4609109250701900762, 4609127417852193082, 13, 13, 4609223308390500770, 21, 13, 13, 4608713117555722962, 4608854464384583826] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_0_5_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_5.r T5_5.r suffix554 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_5.r T5_5.r ([0, 21, 21, 21, 21, 4609038872589215994, 21, 21, 21, 4609029913899788138, 21, 21, 21, 13, 21, 4608305357018957490, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_0_5_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_5.l T5_5.l suffix586 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_5.l T5_5.l ([0, 13, 13, 13, 4141095048754423474, 13, 13, 13, 13, 13, 13, 13, 4078607603580495626, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_0_5_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_5.l T5_5.r suffix610 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_5.l T5_5.r ([0, 4222239006322673298, 4609557627690362042, 4609452023646430370, 21, 13, 13, 21, 4168714779946829530, 21, 4610111532693660978, 21, 13, 21, 13, 21, 4042666767047861714, 4610278743790789494, 4493079506577753054, 4610235141634834958, 13, 13, 4483869996789499146] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_0_5_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_5.r T5_5.l suffix633 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_5.r T5_5.l ([0, 4609249946030179442, 13, 4608915281977476762, 4608626058938188994, 4024608389212612490, 4609979806633231674, 13, 4447515744965429018, 4609460786099758922, 4609399788395939210, 4610076349084648350, 13, 13, 4609364440958043242] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_0_5_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_5.r T5_5.r suffix648 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_5.r T5_5.r ([0, 4609294441455452910, 4609012562601035034, 21, 4608749543199236966, 21, 21, 21, 21, 21, 21, 4610041739819033118, 4609689449295922346, 21, 4609426374084690718] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_0_5_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_5.l T5_5.l suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_5.l T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_0_5_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_5.l T5_5.r suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_5.l T5_5.r ([3727098134151768170] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_0_5_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_5.r T5_5.l suffix665 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_5.r T5_5.l ([0, 13, 13, 4607829128339433626, 4608199302230238810, 13, 17, 4607715568469329826, 13, 13, 4536928031022328010, 4609038968025941738, 13, 13, 13, 4608643143647266826, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_0_5_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_5.r T5_5.r suffix688 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_5.r T5_5.r ([0, 13, 4608371190772630786, 21, 13, 4607979798808512074, 21, 21, 21, 21, 21, 13, 21, 21, 13, 21, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_0_5_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_5.v).add T5_5.v) T1_11 T2_4 T3_0 T4_5 T5_5 suffix64 = some suffix706 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_0 T4_5 T5_5 suffix65 = some suffix706
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix341)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix105)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
            · exact ok_root_0_5_5_b0
            · exact ok_root_0_5_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
            · exact ok_root_0_5_5_b2
            · exact ok_root_0_5_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix143)
            · exact ok_root_0_5_5_b4
            · exact ok_root_0_5_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_0_5_5_b6
            · exact ok_root_0_5_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_0_5_5_b8
            · exact ok_root_0_5_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_0_5_5_b10
            · exact ok_root_0_5_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
            · exact ok_root_0_5_5_b12
            · exact ok_root_0_5_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix340)
            · exact ok_root_0_5_5_b14
            · exact ok_root_0_5_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix586)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix373)
            · exact ok_root_0_5_5_b16
            · exact ok_root_0_5_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix427)
            · exact ok_root_0_5_5_b18
            · exact ok_root_0_5_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix459)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix458)
            · exact ok_root_0_5_5_b20
            · exact ok_root_0_5_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
            · exact ok_root_0_5_5_b22
            · exact ok_root_0_5_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix633)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix610)
            · exact ok_root_0_5_5_b24
            · exact ok_root_0_5_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
            · exact ok_root_0_5_5_b26
            · exact ok_root_0_5_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix665)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix664)
            · exact ok_root_0_5_5_b28
            · exact ok_root_0_5_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix688)
            · exact ok_root_0_5_5_b30
            · exact ok_root_0_5_5_b31

theorem ok_root_0_5_6 : run_root_0_5 T5_6 suffix706 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_6 ([0, 4231492496408225282, 4610138522796695742, 4608468608583607158, 21, 21, 21, 3836341211005248538, 4205768322423464286, 4384553311062468074] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5_7 : run_root_0_5 T5_7 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5_8 : run_root_0_5 T5_8 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5_9 : run_root_0_5 T5_9 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5_10 : run_root_0_5 T5_10 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5_11 : run_root_0_5 T5_11 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix51 = some suffix716 := by
  have h12 : allH [] run_root_0_5 suffix716 = some suffix716 := rfl
  have h11 := prepend (f := run_root_0_5) ok_root_0_5_11 h12
  have h10 := prepend (f := run_root_0_5) ok_root_0_5_10 h11
  have h9 := prepend (f := run_root_0_5) ok_root_0_5_9 h10
  have h8 := prepend (f := run_root_0_5) ok_root_0_5_8 h9
  have h7 := prepend (f := run_root_0_5) ok_root_0_5_7 h8
  have h6 := prepend (f := run_root_0_5) ok_root_0_5_6 h7
  have h5 := prepend (f := run_root_0_5) ok_root_0_5_5 h6
  have h4 := prepend (f := run_root_0_5) ok_root_0_5_4 h5
  have h3 := prepend (f := run_root_0_5) ok_root_0_5_3 h4
  have h2 := prepend (f := run_root_0_5) ok_root_0_5_2 h3
  have h1 := prepend (f := run_root_0_5) ok_root_0_5_1 h2
  have h0 := prepend (f := run_root_0_5) ok_root_0_5_0 h1
  exact h0

noncomputable def run_root_0_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_6.v).add v.v) T1_11 T2_4 T3_0 T4_6 v

theorem ok_root_0_6_0 : run_root_0_6 T5_0 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_6_1 : run_root_0_6 T5_1 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_6_2 : run_root_0_6 T5_2 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_6_3 : run_root_0_6 T5_3 suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_6_4 : run_root_0_6 T5_4 suffix716 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_4 ([0, 0, 1729934207448874430, 4337834800879508162, 4607794987371112562] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_0_6_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_6.l T5_5.l suffix722 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_6.l T5_5.l ([0, 4608653731528946494] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_0_6_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_6.l T5_5.r suffix724 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_6.l T5_5.r ([4608899463712850614] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_6_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_6.r T5_5.l suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_6_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_6.r T5_5.r suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_6_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_6.l T5_5.l suffix725 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_6.l T5_5.l ([0, 4445060411625980406, 2810253506577844154, 0, 17, 4003707806614011950, 3716172536475066374, 17, 3832570801512624622, 17, 3877888758110822406, 17, 3269620840385643366, 4445104593292779526, 3535483649688346630, 3986467747514351622, 17, 4237894784904036846, 3422743781502730758, 4220215183440207878, 17, 17, 17, 17, 17, 17, 3089477529624921346, 4066758897222771038, 17, 4481237935923926906, 0, 3815612618300592134, 4239218876377440262, 4229011381171699718, 4572049799089504262, 3716595265035083782, 4095130308391452678, 3805549247624094174, 4490404347895119878, 4167750793195163998, 21, 4608470048959574566, 21, 5, 21, 21, 4607304356316365102, 21, 21, 0, 17, 1730101625274763634, 2135567433032472002, 17, 17, 17, 2098817236127049514, 17, 17, 17, 610133935850462774, 1955971816476580730, 2433635972471068466, 483637055810477982, 1892081042622963198, 870973931165834510, 2495828834360760506, 2540177485737683234, 3098633936999126218, 17, 17, 17, 0, 3877606850184471382, 4607761760431481142, 4004130852884013062, 4346958087746207750, 2735, 4607480147747717742, 3994701183135359406, 4607735900265562174, 3598383312263463918, 4553146716029526278, 3922643280053108966, 4337422951288094726, 17, 4336973718957818550, 17, 4580168747417608238, 4607875895687820378, 21, 4608255351761293470, 21, 2735, 2735, 4607736098386395750, 4608320573861142998, 4282930369656882134, 21, 4607278581836021806, 21, 3985692527585355186, 4607558986159031118, 4327967031306576518, 4607726700428927334, 4012715350155671034, 4607524734414217990, 4607453167752250350, 3688454849493419954, 4318959037365577058, 4481089268195787606] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_0_6_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_6.l T5_5.r suffix836 = some suffix883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_6.l T5_5.r ([0, 4607735424035872814, 4580168781659717934, 4508735752756772870, 4229424933276778502, 4138815610432398070, 4608354989996049086, 21, 0, 21, 21, 21, 1, 4608051841826775558, 21, 4608184251490721886, 21, 21, 21, 4400851440229736454, 4607568022636323246, 21, 4607717972913192998, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1, 21, 21, 21, 21, 21, 4607938115915325854, 1, 4607787599273337478, 4607330391154934670, 21, 4607418897596146118] ++ tail) = some tail from by
      intro tail
      rfl) suffix883
  | decide +kernel

theorem ok_root_0_6_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_6.r T5_5.l suffix883 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_0.r T4_6.r T5_5.l ([4607313594023166854] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_0_6_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_6.r T5_5.r suffix884 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_0.r T4_6.r T5_5.r ([4607604122472726686] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_0_6_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_6.l T5_5.l suffix885 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_6.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_0_6_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_6.l T5_5.r suffix885 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_0_6_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_6.r T5_5.l suffix885 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_0_6_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_6.r T5_5.r suffix885 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_0_6_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_6.l T5_5.l suffix885 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_6.l T5_5.l ([4400023615951668802] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_0_6_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_6.l T5_5.r suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_6.l T5_5.r ([4174843969540326858] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_0_6_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_6.r T5_5.l suffix887 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_0.r T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_0_6_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_6.r T5_5.r suffix887 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_0.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_0_6_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_6.l T5_5.l suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_6.l T5_5.l ([3159620831483532254] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_0_6_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_6.l T5_5.r suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_6.l T5_5.r ([4609215676241978754] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_0_6_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_6.r T5_5.l suffix889 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_0_6_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_6.r T5_5.r suffix889 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_0_6_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_6.l T5_5.l suffix889 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_6.l T5_5.l ([0, 4401610744433481890, 4608811751378482706, 4607883695423232602, 0, 21, 21, 5, 21, 4608671236590909458, 21, 4608821899924354210, 21, 21, 21, 21, 21, 4607672768800941730, 21, 21, 21, 5, 21, 21, 21, 21, 21, 21, 5, 21, 21, 21, 21, 21, 4500018271751247714, 4608320140580205866, 4608085645075568450, 4608345446939133258, 4607338105770707098, 4607848613444150858, 4607497397391631922, 4607866892858254490, 5, 4608925731161127434, 21, 4609004535674435562, 21, 4608485617474480378, 21, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_0_6_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_6.l T5_5.r suffix940 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_6.l T5_5.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_0_6_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_6.r T5_5.l suffix963 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_0.r T4_6.r T5_5.l ([4608306577308210754] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_0_6_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_6.r T5_5.r suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_0.r T4_6.r T5_5.r ([4608236345860679018] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_0_6_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_6.l T5_5.l suffix965 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_6.l T5_5.l ([4608995748054762778] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_0_6_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_6.l T5_5.r suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_6.l T5_5.r ([4609294652143059926] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_0_6_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_6.r T5_5.l suffix967 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_0_6_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_6.r T5_5.r suffix967 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_04
