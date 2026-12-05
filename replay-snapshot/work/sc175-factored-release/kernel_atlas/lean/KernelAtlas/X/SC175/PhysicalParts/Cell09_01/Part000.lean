import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_1.v).add v.v) T1_9 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 0, 6249081501658126, 0, 6758443282083262, 7197792657858414, 21, 21, 6723804127288798, 7251170175442926, 7048851598126026, 7338796140952998, 0, 0, 7768730413665162, 8352970494684294] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add v.v) T1_9 T2_1 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix18 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([0, 0, 1783433628120493150, 0, 1612613363988168702, 1884240036296876030, 2927346442800721142, 3405535778831446014] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add T4_4.v).add v.v) T1_9 T2_1 T3_1 T4_4 v

theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix26 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_0 ([0, 1281846585823743998, 962284182696472574, 1498081442512494590, 926405408557740030, 2731758635769261398, 2389704966591048766, 611083301592985598, 2146457809761045798] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix35 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_1 ([2092731274402360694] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix36 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_4_10 : run_root_1_4 T5_10 suffix36 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_10 ([0, 4889716304047758, 581166660763830786, 0, 21, 1067458138562179070, 5083813681418214, 573166613211110966, 96224857822522322, 6258418349153534, 17, 1206973407696539614, 563680027189341230, 0, 555389708978273942, 231596729098353974, 335, 335, 690471309470109166, 681508090663599686, 335, 335, 335, 335, 335, 335, 834274235849551742, 519448872788995654, 1603773512686481406, 1059066982832803838, 0, 6275091966422018, 21, 6205461881227634, 0, 21, 335, 335, 335, 723, 335, 335, 335, 723, 335, 723, 21, 5620426442812918, 0, 17, 0, 335, 335, 335, 335, 335, 335, 335, 335, 17, 335, 17, 0, 0, 335, 335, 335, 335, 335, 335, 335, 335, 226369145745176158, 3977193049116620666] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.l suffix111 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.l ([982841927640768510] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.r suffix112 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.r ([925535210040283134] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.l suffix113 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.l ([6739837601943094] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.r suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.r ([394558586645688318] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.l suffix115 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.l ([2197946317092179966] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.r suffix116 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.r ([2379774178038582886] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.l suffix117 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.l ([1640990325498162686] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.r suffix118 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.r ([2092106751756659902] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.l suffix119 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.l ([0, 168044802511347710, 1, 6486618677231110, 6688765582565102, 1207658609942859774, 1334255962127839230, 342851604345118718, 996730795288719358, 456275333005074270, 492602999592878078, 6451812085947902, 6671559758839550, 1324664642690420734, 1442289932764876798, 0, 675, 675, 731, 675, 675, 675, 335, 675, 675, 675, 675, 675, 335, 675, 335, 335, 731, 731, 731, 731, 1576892446390554622, 731, 731, 731, 731, 675, 731, 731, 1594915769737179134, 675, 731, 675, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 731, 731, 731, 675, 675, 731, 731, 675, 675, 675, 675, 675, 675, 675, 675, 1077621005974360062, 6020906078973862, 150417285629968382, 996042478406307838, 1163154592110284798] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.r suffix204 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.r ([0, 6890860939927542, 1042356911129841662, 1, 1, 33921632544391166, 349349038593949694, 1577828496335515646, 1, 0, 675, 731, 731, 675, 731, 675, 731, 675, 675, 675, 731, 675, 675, 675, 675, 731, 731, 731, 731, 731, 675, 675, 731, 1344397024099848190, 1, 1325688369461039102, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.l suffix241 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.l ([0, 21, 21, 6494603424566678, 6793163755761518, 21, 21, 6917593018276802, 7075776621616310, 21, 0, 731, 731, 731, 731, 335, 731, 335, 731, 723, 731, 723, 731, 335, 335, 335, 335, 731, 731, 731, 731, 731, 731, 731, 723, 731, 723, 723, 723, 731, 723, 723, 0, 731, 731, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 0, 731, 723, 335, 723, 723, 731, 723, 723, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 393566298205351934, 21, 21, 6759159786618374, 5552716335341090, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 21, 0, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.r suffix382 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.r ([0, 7198410889895430, 403408353722630142, 862968419699544062, 7645431619210846, 7242713368329662, 7409568485564142, 7453566441331706, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 764004040761573374, 8471396520545522, 8142127260024670, 718159216029183998, 1, 21, 6934909789462254, 21, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 1006679794153574398, 7162496072060758, 349655360049844222] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.l suffix453 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.l ([0, 2594079872546959118, 2675575133147828222, 2296894369760432126, 1437313218193682430, 3536469205907045250, 2729188213186293430, 2828618733153751038, 0, 335, 675, 335, 335, 335, 675, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2612261919874535422, 2477074749162278910, 731, 17, 3841575830278323742, 2648123840074838014, 675, 335, 675, 17, 675, 335, 335, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 335, 675, 675, 675, 731, 731, 3688453782082150110, 3823561500186214262, 731, 731, 675, 675, 675, 675, 675, 675, 675, 675, 17, 4228884651180629502, 4192952414136761234, 0, 4436375491829398534, 4265608141996759946, 4112863987035093450, 3995994697145751962, 13, 675, 675, 335, 675, 4373800086270687746, 4238947184214219194, 4140127477432940674, 4041215411431684202, 4409459447214980018, 4247646520070576970, 675, 675, 4526509056889650090, 675, 4373852862853962194, 4247971975671765402, 2486485349558824958, 2540036891238764302, 2630530554959441918, 4183848465832189462] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.r suffix553 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.r ([0, 2748230350384877566, 2595586491508166654, 2695175684864921286, 3370363785258666786, 2892310701544787966, 1, 0, 675, 731, 675, 731, 675, 1, 675, 731, 675, 675, 675, 675, 675, 675, 675, 675, 731, 731, 731, 1, 731, 731, 675, 675, 675, 675, 675, 675, 675, 675, 2875310873438916534, 3959583269752945966, 3554993777543281394, 3415742828942101178, 2568130182454505470, 2694196160849580030, 1, 3806522455048494326, 3581936210084527158] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.l suffix600 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.l ([0, 1540842494524108798, 2091394268372971070, 1785967530790570794, 3253393340542994898, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2116927387918168062, 731, 731, 4246925240312962430, 365280547171203990, 335, 335, 335, 335, 335, 335, 335, 335, 0, 731, 731, 731, 731, 731, 731, 731, 731, 335, 675, 335, 731, 335, 675, 335, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 731, 675, 335, 731, 0, 731, 335, 335, 723, 335, 335, 335, 731, 335, 723, 723, 335, 0, 731, 731, 731, 731, 731, 731, 731, 731, 335, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 3888207373561894946, 3807292113867307050, 3726482407549015770, 13, 13, 335, 675, 335, 731, 335, 3897434475133802338, 335, 13, 4112872783128115658, 3995985901052737954, 3897179388436150354, 731, 335, 731, 335, 731, 4158133079849384074, 4059212217755113586, 335, 3924412092424509314, 1014353013248095902, 0, 335, 731, 13, 335, 13, 335, 731, 731, 13, 2081679695890100222, 0, 2333056532665126910, 731, 723, 723, 3841575950310989366, 4174841498245758398, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 320499924262674430, 0, 731, 731, 731, 731, 723, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 3931866781001366474, 3608496013284154218, 3235378941857569202] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.r suffix805 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.r ([0, 2344088428454735174, 13, 2137389038836239162, 13, 0, 731, 731, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 675, 731, 731, 731, 2569611457107143870, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 2344792115955182274, 0, 13, 13, 731, 13, 675, 731, 731, 731, 13, 13, 13, 731, 13, 731, 731, 731, 731, 731, 731, 13, 13, 13, 13, 13, 3118945058757118026, 13, 2262390487751749630, 2415987692281573094, 1938764461941272078, 0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 2515058096136105982, 78900961538715634, 2164296286695067030, 3415382189069736746, 3289633243257629426, 3136607613269043690, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.l suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.l suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.l suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.l suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.l suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.l ([644770185930207230] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.r suffix933 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.r ([1078332939342581758] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.l suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.l ([59842064526000126] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.r suffix935 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.r ([0, 1006011943499886590, 312906107559014398, 637402294137843710] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.l suffix939 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.r suffix939 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.r ([2757280988419727358] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.l suffix940 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.l ([0, 2225382570444320766, 1550383191392407550] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.r suffix943 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.r ([0, 2325002240930877438, 1, 1803103185928990718, 2001674487663898622, 3199156630339189754, 3091439675239357346] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_9 T2_1 T3_1 T4_4 T5_11 suffix110 = some suffix950 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_1 T4_4 T5_11 suffix111 = some suffix950
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix112)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix114)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix118)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix204)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix950 := by
  have h12 : allH [] run_root_1_4 suffix950 = some suffix950 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

theorem ok_root_1_5 : run_root_1 T4_5 suffix950 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 2155640931362565002, 25843795360976894, 1813376155549166750, 0, 0, 0, 21, 21, 0, 8010916357606018, 21, 0, 1174537911520323250, 439707901820152966, 0, 1831786379422779522, 13, 1435056195410332726, 1876417754691980294, 2911744291526011146, 13, 21, 7399320502578590, 6729421880335982, 0, 1078638866223337470, 1515786736363007870] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix978 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix980 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix982 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix982 := by
  have h12 : allH [] run_root_1 suffix982 = some suffix982 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add v.v) T1_9 T2_1 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix982 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([0, 2713017870364363722] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix985 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix986 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 13, 13, 13, 0, 0, 3869009900968721146, 3388527717441751650, 0, 3627262478174582818, 0, 13, 13, 13, 13, 13, 3028415669012069042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix1003 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 13, 0, 13, 2677592295065176650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix1008 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1008 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1008 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1008 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 7966384691350418, 7496377972845178, 8406017166932370, 0, 7249194593979378, 1930874366366181994, 989705607348140642, 2164375452253841914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add T4_10.v).add v.v) T1_9 T2_1 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix1017 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix1017 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([0, 8169501323816206, 836762515208203726, 7840326306515626, 0, 7276569574591694, 21, 7830019094453050, 8037310603058230, 7610417525652098, 8345791889791370, 7742890813102922, 0, 7057542855855518, 503495691812220110, 188059274821020790, 1291111652160236426, 1062574221842590798, 0, 8775211780241946, 531255199318473314, 8450186049034490, 197945138486040938, 1544477171726211098, 738587393094719138, 1373366988913784570, 0, 1498922910338214378, 1336731940080478538, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.r suffix1050 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.l suffix1050 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.r suffix1050 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.l suffix1050 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.l ([0, 21, 6256103288221262, 7301657166937334, 7240663757172398, 537591777803743230, 7038199636737070, 6237116026879598, 6889189562940838, 275952330294988798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.r ([1014212133244252158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.l suffix1061 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.l ([0, 231093758154977278, 969535263063134206, 475501731529232382, 159801466224545790, 0, 1, 551, 1, 551, 1114389673986715646, 1748151832876871678, 7197258314513926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.r suffix1074 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.l suffix1075 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.l ([1796500850146200934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
