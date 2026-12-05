import MUB6Joint.FirstArithmetic.Parts.Slab00_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_4.v).add v.v) T1_0 T2_4 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_0.v).add v.v) T1_0 T2_4 T3_0 v L5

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

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 13, 0, 0, 13, 3926004184480507954, 2382030374100384090, 2940319247751116770, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 4079073794611611850, 4088028217941215210, 4610626248491501194, 3817966171428337642, 3898973790724155146, 4610828429799077122, 13, 4322659600670599202, 9, 4070572370889967410, 9, 3039415182597621842, 3584861064269936354, 0, 3521670455976219898] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix37 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([0, 3790447596256471274, 4609320194019310202, 13, 3898692317431875618, 13, 3970011039396473162, 0, 0, 13, 13, 13, 4448219431987283978, 13, 13, 13, 0, 21, 21, 21, 21, 13, 21, 21, 4609522873442428802, 4609786404163315466, 4222309375007582370, 3790227693663053954, 0, 13, 21, 21, 21, 13, 21, 21, 4609346676452837498, 0, 13, 13, 13, 4169040235656398666, 13, 13, 13, 13, 13, 13, 13, 3943921827039954554, 13, 13, 13, 13, 17, 13, 13, 13, 13, 4097338883192997554, 13, 13, 13, 0, 4241159401733654282, 21, 4610507373748938178, 21, 13, 21, 21, 21, 4088124975425775122, 4610784510092297214, 4457494911903868042, 21, 13, 13, 13, 21, 4439665230605322050, 21, 21, 21, 13, 21, 4232613997060662850, 4611127686141183122, 4565906758075229442, 21, 13, 4322386922156254914, 13, 21, 0, 4223188984920987594, 4610375647671698930, 13, 4483940365884991322, 4609988619955771290, 21, 3880924209409804010, 4592545726706902146, 13, 13, 4492921177531295402, 4609909660975842586, 17, 21, 17, 13, 13, 21, 0, 21, 21, 21, 21, 21, 21, 4610507786409698070, 1, 21, 21, 21, 21, 17, 21, 21, 17, 21, 21, 21, 13, 3700358011154622458, 0, 13, 13, 21, 21, 13, 13, 13, 21, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 13, 13, 13, 21, 13, 13, 13, 4456531740204148578, 3791006147610183498, 3953426004862895634, 4610322853875017290, 4610551337520358706, 13, 3799621920599984042, 4609803798244575098, 4447814811801036602, 0, 3809794601735914462, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix211 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([0, 4609100721660000466, 0, 4608881759077013498, 21, 4609540916709090666, 4609786954053362818, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608846815432984002, 21, 21, 21, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix255 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([5, 4518960099443611418] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix257 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([3545176977293974058] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix258 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix258 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix258 := by
  have h12 : allH [] run_root_0 suffix258 = some suffix258 := rfl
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

theorem ok_root_1 : run_root T3_1 suffix258 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 4518403458606344882, 0, 0, 21, 4608723033561794930, 4608678422290450602, 4608862891177748682, 4609276375933708402, 4609408008217241738, 0, 0, 4608270791505820578, 4607997185245891146, 4607980795809175770, 4499102223101242026, 4373002249796127170, 0, 0, 21, 21, 21, 21, 21, 21, 4610008253903764022, 4608478143451109282, 4608306731113637786, 4608139329961396426, 4608130774134933690, 4608210128357132234, 4608166267945764762, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608609940012127818, 21, 4607848544003491922, 4607848689973594178, 4607849068022843162, 4607840357770454794, 21, 21, 21, 21, 4608582794071713874, 21, 21, 21, 0, 21, 21, 21, 4607752379211810858, 21, 4045546057919109358, 0, 4608007896064091522, 21, 0, 3600367453655274994, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix369 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1181891433097546918, 0, 0, 0, 0, 0, 0, 4607532614438561690, 4607691012773635922, 4607884955356113298, 0, 4607867183834342874, 0, 13, 1957548507721087530] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix384 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1685802009893686750, 0, 457005407380467278, 6865295580262166, 1159672450172931302, 853489299744411014, 1217445242027961678, 13, 13, 13, 0, 691430082540219806, 304349213147319918, 9, 1006857969047489870, 1272930840847035622, 1199984997529206118, 1686241815106325542, 1632242600168680518, 1776859165546200134, 0, 6047087131201526, 401743042952376318, 6433608900365998, 5905435540893510, 492638345200095086, 6407863855714206, 14904194551648254, 824774455461555998, 464679999402217382, 17, 1234804331167731214, 1077275101383994798, 815160059484368678, 0, 6179243081814014, 1, 6556960235073214, 6979284213608270, 5958276448030510, 1, 817117205947887246, 807379338586157054, 96708640494391214, 601533667576975062, 96127265811337214, 0, 493551889039175630, 961292218976301054, 969215098970574478, 645215410661306110, 500154213299507198, 1388137824554503710, 1387116971294068622, 0, 13, 644955925708115486, 1, 13, 322126117778333102, 5897743455022462, 6214342514413326, 1677155450536709222, 1289049836659911758, 1514335370607603214, 13, 13, 13, 753732809501068582, 1130957658318110198, 17, 13, 13, 1765903632506039282, 0, 1, 2127259656326401742, 1290778268408831406, 898296537561763838, 1, 2226348315514354814, 2144311554018655830, 0, 5083976119357086, 104470756181577726, 1, 1576356476453687294, 581571279306992846, 518591252793847614, 1094382737939099414, 17, 17, 17, 17, 17, 0, 1, 1, 1163251636045377534, 1, 1639906741886480382, 2287836648292544070, 1, 17, 0, 0, 0, 275377542262816766, 545866215515553790, 933548827023212542, 1360094502436220510, 1675345866391424838, 0, 2280892887141801254, 2218502199921859378] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add v.v) T1_0 T2_4 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix499 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0, 7577384552144358, 385871402681839022, 674598757987999166, 1362457631348415510, 1624246737268907010, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add T4_1.v).add v.v) T1_0 T2_4 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_4 : run_root_4_1 T5_4 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_5 : run_root_4_1 T5_5 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix507 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix507 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_9 ([0, 13, 4969369405386166] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_4_1_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.l ([6969827404934470] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_4_1_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.r suffix512 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.r ([7365746062912918] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_4_1_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.l suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.l ([6538419650325830] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_4_1_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.r suffix514 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.r ([6810969726733662] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_4_1_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.l suffix515 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_4_1_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.r suffix515 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_4_1_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.l suffix515 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_4_1_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.r suffix515 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_4_1_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.l suffix516 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.l ([0, 7726488847117266, 21, 7916093588704106, 7453929690516426, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_4_1_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.r suffix522 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.r ([0, 8223041899383974, 8161818016001238, 7708505886182654, 21, 8213972374383750, 8522937704754398, 7933127487745294, 8759586141327142, 8460979416730386, 7959271696018250, 8513184878431342] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_4_1_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.l suffix534 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.l ([0, 21, 21, 7040255801101390, 6538650958220582, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_4_1_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.r suffix541 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.r ([0, 21, 21, 21, 7312398358564206, 6863428356705894, 21, 21, 21, 21, 7479755270245782, 8222423490908094, 6995532172684974, 376931897179549694, 21, 8081815786802350, 21, 7751524405136702] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_4_1_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.l suffix559 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_4_1_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.r suffix559 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.r ([7840550335605782] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_4_1_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.l suffix560 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_4_1_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.r suffix561 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.r ([0, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_4_1_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.l suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.l ([6319792869867334] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_4_1_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.r suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.r ([331265035718369022] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_4_1_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.l suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.l ([5611080527171342] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_4_1_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.r suffix568 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.r ([6002463900880790] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_1_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.l suffix569 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_1_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.r suffix569 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_1_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.l suffix569 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_1_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.r suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.r ([6978250774899902] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_4_1_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.l suffix570 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.l ([0, 13, 13, 6820715090611366, 21, 13, 13, 6715771138657302, 13, 384033021651393854, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_4_1_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.r suffix583 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.r ([0, 7907341613735398, 7269178361626118, 7559157709310998, 8117533588913502, 503264060793019566, 1089254709878857110, 7313759120043558, 485490704437854206, 8320860763527986, 5, 7656249211784058, 8399278452514110, 591752509287046814, 1551476874964777874, 1199439640206597382, 1794687988194614710, 13, 313101327360498610, 1061287318888913966] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_4_1_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.l suffix603 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.l ([0, 21, 6248754422091070, 5426148085673574, 21, 21, 5721684223503218, 6073321575959766, 5136323105844758, 21, 21, 166800310563876542, 17, 914389052036115494, 17, 41517557539998418, 121605778609417090] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_4_1_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.r suffix620 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.r ([0, 6653104109309606, 41854673449086974, 7101524750101598, 7593805403340182, 6582306305101046, 7083211286302278, 0, 1, 1, 21, 1, 21, 1, 7656153729526650, 8372334744145694, 7198653679266990, 1, 7708810728868282, 8143791971978138, 7418470956616250, 7884126847773814, 6328100041330190, 1, 1, 6899665800088394, 7259889060330878, 6415829303766046, 1, 15256820589063382, 772414479057154046, 122160137176821486, 1, 6944015054080522, 7392134677408942, 6416223812209346, 6837813430922766, 0, 1, 8811633406455406, 1, 1, 1, 305196194719096830, 1, 1, 0, 1, 21, 1, 21, 1, 6371670226100014, 1, 1122115714698371070, 1, 7013777629874946, 7523194909249022, 6274776866847862, 349101291058425854, 1, 5602148026510742, 1, 17, 1, 1369102049583058438, 1, 17, 1, 5505871285406726, 258133034373197822, 779130567788260518, 1315585430525194238, 0, 1, 1, 1, 1, 0, 21, 21, 21, 21, 21, 21, 21, 8038308028172810, 21, 21, 21, 21, 21, 21, 7453446081973074, 21, 7145497052769250, 21, 21, 21, 21, 7234071627114706, 7567996718885474, 6908590507903266, 7242451183561450, 13, 7655932022016314, 21, 21, 0, 8187369640578094, 1, 21, 21, 1, 8451329195748266, 54040895155068374, 8266422322572358, 1, 21, 8662229554777010, 21, 8512532840246302, 7813708022119702, 1, 7831446228990802, 21, 1, 8020544529022086, 8732323730243526, 7708077202656614, 1, 7976684491033242, 8416085465021542, 7752272550603522, 8187189595512054, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6723155948481750, 21, 5984052579741334, 21, 21, 21, 21, 21, 6793738921438154, 21, 6010689334250846, 21, 21, 21, 21, 0, 1, 1, 21, 1, 21, 1, 8072633440259398, 1, 7821420836876070, 1, 21, 8380351010729166, 21, 8256802082237942, 1, 1, 21, 1, 21, 1, 7294334606135030, 1, 538006057504903166, 1, 7488243856984986, 7958216458485230, 7118576231632022, 7654270489722806, 464670715057700862, 986295949260754854, 6345623977385366, 5434970891226758, 914468216780230478, 0, 1, 1, 1, 1389081710242570094, 1, 1739746351081955326, 1, 5, 2738274579670638374, 0, 1, 17, 1, 17, 1, 17, 1, 1, 17, 1666339184053579342, 17, 17, 17, 17, 17, 17, 0, 1, 1, 1, 1, 0, 13, 6776504143248454, 5976386180311810, 6266253690281254, 7128270345411218, 21, 6811559599708930, 13, 6724087997831970, 5836052083812730, 6143468788177922, 13, 7137298119502202, 13, 6794199086385626, 13, 644815079413390266, 806214701780412810, 950461410604071974, 13, 13, 23656928970783386, 250067717644623654, 4925226787589606, 393144232649367550] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_4_1_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.l suffix876 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.l ([7207760497609474] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_4_1_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.r suffix877 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.r ([8056832513858710] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_4_1_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.l suffix878 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.l ([5937327601952226] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_4_1_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.r suffix879 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.r ([0, 21, 21, 21, 21, 21, 7884179384896338, 21, 7470453943413658, 21, 21, 6917344111905362, 7567980217457642, 6292572584299202, 6907865425103950, 7382820042598986] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_4_1_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add T4_1.v).add T5_10.v) T1_0 T2_4 T3_4 T4_1 T5_10 suffix510 = some suffix895 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_4 T3_4 T4_1 T5_10 suffix511 = some suffix895
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix516)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_4_1_10_b0
            · exact ok_root_4_1_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix514)
            · exact ok_root_4_1_10_b2
            · exact ok_root_4_1_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
            · exact ok_root_4_1_10_b4
            · exact ok_root_4_1_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
            · exact ok_root_4_1_10_b6
            · exact ok_root_4_1_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_4_1_10_b8
            · exact ok_root_4_1_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
            · exact ok_root_4_1_10_b10
            · exact ok_root_4_1_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix560)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
            · exact ok_root_4_1_10_b12
            · exact ok_root_4_1_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
            · exact ok_root_4_1_10_b14
            · exact ok_root_4_1_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_4_1_10_b16
            · exact ok_root_4_1_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
            · exact ok_root_4_1_10_b18
            · exact ok_root_4_1_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_4_1_10_b20
            · exact ok_root_4_1_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_4_1_10_b22
            · exact ok_root_4_1_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix876)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
            · exact ok_root_4_1_10_b24
            · exact ok_root_4_1_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix620)
            · exact ok_root_4_1_10_b26
            · exact ok_root_4_1_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix878)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix877)
            · exact ok_root_4_1_10_b28
            · exact ok_root_4_1_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix879)
            · exact ok_root_4_1_10_b30
            · exact ok_root_4_1_10_b31

theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix895 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_11 ([0, 125994287577505790, 0, 8916800286010998, 8616986059509574, 8961871797828862, 8055041531038806, 1732613654576110694, 0, 152917794298798078, 449406877484306430, 1471210512661355942, 1380592363935932414, 1480847113335085730, 0, 8609436235586758, 8151558580784398, 8477649669012226, 21, 5, 7883476179099326, 8020150436027290] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix507 = some suffix917 := by
  have h12 : allH [] run_root_4_1 suffix917 = some suffix917 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

theorem ok_root_4_2 : run_root_4 T4_2 suffix917 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 0, 5975040469126622, 6273592403594750, 21, 6036655818346038, 0, 21, 294539065895952382, 1, 6810462937992398, 7425330447535718, 293820472225652734, 21, 0, 21, 21, 21, 6404675640523790, 22551905027633150, 256712671518310142, 0, 1, 5807898217516574, 1, 959519670408380414, 1, 5728853270744486, 69481836075986942, 526927344187194998, 987304575179513854, 17, 2630108112117452486, 1031331610637020318, 1067623277215485950, 17, 2098682961701924278, 1279027704619376190, 5904835587951450, 0, 21, 21, 21, 7030228654361630, 5693377524771698, 6369697602407710, 21, 21, 5381966885333834, 6062934142422310, 743100951642802914, 518315712681766310, 6881176691870338, 9, 5379721130540086, 0, 800136608378367630, 7688904805690438, 998057498515442394, 0, 1, 1920196460277870590, 0, 7803348763422174, 421631930809921150, 21, 7521908570459066, 88173183089983486, 1132110111722622662, 7549087298669546, 9, 1515637204413180426] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix989 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([932627924098481446, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix991 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([2444261560630122834] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix499 = some suffix992 := by
  have h12 : allH [] run_root_4 suffix992 = some suffix992 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix992 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2399317194195343362, 0, 0, 21, 8758859082930674, 2652044044217948298, 0, 21, 21, 6589892329990338, 0, 21, 7433505418807794, 7948854223399330, 286744222976501946, 2362991233021823202, 6123102752446570, 0, 2398254770086676834, 0, 843836416530476702, 2533424331676616546, 3161936832910903354, 0, 2640161687278140186, 3099019328709409258, 0, 3233626507164227610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix1020 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([7637185392346906, 2084014347261839402, 6696063980508418, 7346081821111714, 9, 2028836456261626850, 2191141964600018114, 3500260675355854754, 0, 9, 0, 3805548501228853514, 3297758872273426986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1034 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1034 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1034 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 836169793643363534, 7603489859250530, 0, 0, 1678386346902690362, 8575853635053154, 2256302499438714958, 2993226889332593510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add v.v) T1_0 T2_4 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix1044 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix1044 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix1044 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix1044 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([8291149448432410, 0, 7435664330566838, 21, 0, 755522057753185670, 8043537503460502, 1994204528730023690, 98936049139899194, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add T4_4.v).add v.v) T1_0 T2_4 T3_11 T4_4 v

theorem ok_root_11_4_0 : run_root_11_4 T5_0 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_11_4_1 : run_root_11_4 T5_1 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_04
