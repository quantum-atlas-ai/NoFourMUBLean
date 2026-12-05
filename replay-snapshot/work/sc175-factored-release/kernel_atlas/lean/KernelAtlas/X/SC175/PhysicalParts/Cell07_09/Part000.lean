import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_9.v).add v.v) T1_7 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3000851705072138426, 0, 484456174742150182, 5, 5, 1949528874115143962, 8248667716348378, 8380325711088026, 0, 0, 21, 0, 0, 6985775760701914, 6519256086404042, 7558525512035002, 0, 7118834294794610, 97146581069544090] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_1.v).add v.v) T1_7 T2_9 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([2999404688743254810, 0, 2740548872726517218, 7708077774595458, 0, 7285857477495050, 7136126722238338, 88843773630756698, 773047560126473158, 7048869344397554, 6776349618063178, 0, 9, 2389250100959385730, 997577020789496546, 1005915958096697882, 2713464932363410130] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix36 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([2909332361792985098, 3018558172605444894, 2551538324442894342, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix41 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([2765216625018083162, 2954368144224236922] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix43 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix43 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix43 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix43 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix43 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix43 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix44 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 132378747554868690, 1351395740059966798, 0, 0, 21, 21, 21, 0, 1004960967882964118, 6785377613662306, 0, 0, 6615911006522542, 21, 8614177418803850, 0, 259285152444718374, 1263606263611136698, 5, 3226639095866333290, 2281498484043422450, 5, 0, 441352571862160874, 1697557362295969954, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_1.v).add T4_10.v).add v.v) T1_7 T2_9 T3_1 T4_10 v

theorem ok_root_1_10_0 : run_root_1_10 T5_0 suffix71 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_0 ([0, 0, 5665439316851822, 4984227925032190, 436854768727637454, 194161555756928654, 571962452630933390, 0, 1139416481942875502, 17, 1242998994190913270, 1675344699825163886, 0, 1612295396415786070, 1963576141262146630, 3017419398765280106, 3008412044703284098, 2017619414350925230, 2260813733780835702, 3296994453461408714, 3368700203770166390, 0, 2206770503708683310, 17, 17, 2431950485001301318, 17, 3269620857198591086, 17, 0, 1040785311164395518, 0, 0, 2504008251356749654, 2612094521819463398, 3333577275156208498, 3423297458350857270, 3423745964370828250, 0, 2711173636048281246, 2756209571999788630, 3526466876366396702, 3449764833468423502, 3499999320524987558] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.l suffix116 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.l ([0, 6431051014052562, 21, 6195549319338866, 21, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 5239546139958374, 21, 21, 6589071383681970, 7222763156240954, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 5195299478945278, 6352379963448178] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.r suffix229 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.l T5_1.r ([0, 7505191112456026, 21, 0, 127, 127, 127, 127, 127, 127, 127, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.l suffix241 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.l ([0, 6043756671106050, 6870996719860306, 4509135412158038, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1022322891136777702, 797373572640144866, 283732552910757342, 5675158177651658, 4676646959308382, 6263255156489510, 7134557178272578, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1112394467876900622, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1130540849712750590, 1257381955921981438, 355789859194027910, 5806833150655830, 212149792098959358] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.r suffix326 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.l T4_10.r T5_1.r ([0, 88552417360082946, 673791738552252698, 53037967819667834, 827424083783080626, 7038731810306738, 42777188293934302] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.l suffix333 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.l ([0, 0, 1130409557967998358, 127, 2513015587950578718, 2585073517020953394, 1148423956561169918, 127, 127, 127, 2693159633115987030, 127, 0, 127, 127, 127, 127, 0, 127, 127, 547, 127, 2576065965470034982, 547, 547, 547, 127, 127, 127, 127, 127, 547, 127, 547, 127, 127, 127, 127, 127, 2549044213128940702, 127, 2576065793654623390, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 3197651950397037034, 3126536078954206802, 3269621334099221138, 0, 547, 547, 127, 127, 547, 3751814254269831706, 1324065011565464662, 4528377023917058, 0, 127, 127, 127, 127, 2873303738486332550, 651, 2846282080533970070, 127, 127, 127, 1648323609545412238, 127, 127, 127, 399, 651, 399, 127, 127, 2792238713257229558, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 2657130647110180046, 127, 2657130621290118350, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 2756209873246756094, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 3297522412039445058, 0, 651, 127, 3942034266296162258, 651, 3933475899453740650, 127, 127, 3906040627854317578, 4050472638219294418, 3671312307624876442, 127, 3472758228691983146, 0, 127, 127, 127, 127, 3959960721055291410, 13, 547, 547, 127, 127, 127, 127, 3869514765973854506, 127, 127, 127, 127, 3914959874768771138, 4068416685139302154, 547, 127, 127, 127, 127, 127, 3833653060312242434, 3951050261601982442, 3833538719718054218, 127, 1067359936345189886, 5469627637075022, 1648324193266773398, 5871042532019554, 3125505815432379470, 3170982101340134154] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.r suffix570 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.l T5_1.r ([0, 7533515817595686, 13, 0, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1161822493622584086, 0, 127, 0, 127, 127, 127, 127, 13, 127, 127, 127, 0, 127, 127, 0, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_1_10_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix618 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l ([0, 547, 127, 547, 547, 547, 547, 547, 547, 1459172399183514982, 17, 17, 17, 127, 127, 547, 127, 547, 127, 547, 547, 17, 127, 17, 127, 17, 127, 17, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_1_10_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix647 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127, 547, 127, 547, 127, 547, 547, 127, 1197963612080631150, 2630109358390913922, 17, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_10_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix676 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l ([2152728054049881146] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_1_10_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix677 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r ([0, 547, 708457133623998938, 547, 547, 547, 127, 547, 1023282298914602246, 547, 547, 547, 547, 1585273179841269214, 127, 547, 547, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_1_10_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l ([3269621110509607666] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_1_10_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix697 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r ([0, 547, 547, 547, 127, 547, 547, 547, 547, 547, 547, 127, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_1_10_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_1_10_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix713 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r ([0, 547, 547, 547, 547, 547, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_1_10_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix723 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l ([1819460953018821694] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_1_10_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix724 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r ([491428918920899534] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_1_10_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_1_10_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix726 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r ([1882511630653549654] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_10_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix727 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_1_10_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r ([2981390846035647170] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_1_10_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_1_10_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r ([3044441012934200106] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_1_10_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix730 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l ([0, 127, 127, 547, 127, 547, 127, 547, 127, 127, 127, 17, 127, 2657130595478441166, 127, 17, 127, 127, 127, 127, 127, 127, 127, 547, 127, 127, 127, 2035633168523652598, 127, 2720181007424617726, 127, 17, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_1_10_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix763 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_1_10_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix796 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l ([0, 547, 547, 17, 547, 547, 547, 547, 17, 17, 547, 2080669164671544878, 127, 2044640272987303606, 547, 547, 17, 547, 127, 17, 547, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_1_10_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r ([0, 127, 127, 547, 547, 127, 127, 547, 547, 127, 127, 17, 1459174392745828058, 127, 127, 547, 547, 127, 127, 547, 127, 127, 127, 547, 127, 127, 127, 1837474595622416142, 127, 127, 127, 547, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_10_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l ([3679457695829597230] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_1_10_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix852 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 547, 547, 547, 547, 127, 127, 127, 127, 547, 547, 547, 547, 127, 127, 127, 127, 547, 127, 547, 127, 127, 127, 127, 127, 547, 127, 547, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_1_10_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix885 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l ([3553347886672968790] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_1_10_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix886 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r ([0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 127, 547, 547, 547, 547, 547, 547, 547, 127, 547, 547, 547, 547, 547, 547, 127, 127, 547, 547, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_1_10_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l ([2053648124984618326] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_1_10_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r ([275220673018523646] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_1_10_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix921 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l ([2305849678083435806] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_1_10_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r ([1252140563346870270] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_1_10_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l ([3107491227730844750] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_1_10_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r ([3431751049088752654] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_1_10_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix925 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_1_10_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix926 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r ([3404729167597124678] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_1_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.l suffix617 = some suffix927 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.l suffix618 = some suffix927
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_1_10_1_b6_b0
            · exact ok_root_1_10_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_1_10_1_b6_b2
            · exact ok_root_1_10_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_1_10_1_b6_b4
            · exact ok_root_1_10_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_1_10_1_b6_b6
            · exact ok_root_1_10_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_1_10_1_b6_b8
            · exact ok_root_1_10_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_1_10_1_b6_b10
            · exact ok_root_1_10_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_1_10_1_b6_b12
            · exact ok_root_1_10_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_1_10_1_b6_b14
            · exact ok_root_1_10_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
            · exact ok_root_1_10_1_b6_b16
            · exact ok_root_1_10_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_1_10_1_b6_b18
            · exact ok_root_1_10_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_10_1_b6_b20
            · exact ok_root_1_10_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_1_10_1_b6_b22
            · exact ok_root_1_10_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_1_10_1_b6_b24
            · exact ok_root_1_10_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_1_10_1_b6_b26
            · exact ok_root_1_10_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_1_10_1_b6_b28
            · exact ok_root_1_10_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_1_10_1_b6_b30
            · exact ok_root_1_10_1_b6_b31

theorem ok_root_1_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.r suffix927 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.l T3_1.r T4_10.r T5_1.r ([0, 0, 127, 127, 127, 127, 127, 127, 127, 127, 2235794708258260922, 0, 3897069427477173954, 5540677433088482, 950267721645776030, 3517416859350555098, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 2048283531400553842, 0, 127, 127, 9, 127, 127, 547, 127, 127, 127, 127, 3995867143992097058, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 2480237450445121234, 0, 127, 127, 547, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 3565491783956890666, 0, 127, 547, 547, 547, 547, 127, 547, 547, 127, 127, 547, 547, 547, 547, 547, 127, 127, 127, 127, 127, 127, 547, 547, 3538197077812487650, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 719607644304824098, 1549677651313692670, 1867405016703912066, 0, 127, 127, 127, 127, 127, 127, 13, 0, 127, 127, 127, 127, 127, 127, 547, 127, 3501588185330394994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_1_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.l suffix1080 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.l ([6194754722048658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_1_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.r suffix1081 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_1_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.l suffix1081 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.l ([4853427854417230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_1_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.r suffix1082 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.l T4_10.r T5_1.r ([6274339451272074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_1_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.l suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.l ([4555645476564478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_1_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.r suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.l T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_1_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.l suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.l ([774627402186092410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_1_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.r suffix1086 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_1.r T4_10.r T5_1.r ([0, 5302492118879622, 923245218640899942, 2819261980735724590, 3098484667562400886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_1_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.l suffix1091 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.l ([0, 7468748650404642, 0, 127, 127, 127, 127, 5902538749656782, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 6519247923580142, 348880097998163966, 7812041031650606, 943091357032124414, 7846739527479222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_1_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.r suffix1152 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.l T5_1.r ([0, 21, 8309629074758106, 21, 8608636317125210, 18011401158401002, 7830062194715662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_1_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.l suffix1159 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.l ([0, 0, 127, 127, 127, 127, 127, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1550087986436837374, 1132550737720827902, 6026353014202238, 816296135067025406, 935236521494917118, 1669015568808415230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_1_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.r suffix1191 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.l T4_10.r T5_1.r ([0, 170755753529670546, 1062469141173450802, 1426547815138687834, 7407918214749246, 7302149205630854, 1017388417110064182, 9, 7948525181886054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_1_10_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix1201 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l ([0, 399, 127, 127, 127, 399, 399, 399, 127, 127, 127, 399, 399, 127, 399, 399, 399, 399, 127, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_1_10_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix1221 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r ([0, 127, 127, 127, 127, 7410204798913374, 127, 127, 127, 127, 127, 127, 127, 7822628463402606, 127, 127, 127, 399, 93739416098446154, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_1_10_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix1246 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l ([0, 127, 127, 127, 127, 399, 127, 127, 127, 127, 127, 127, 127, 2855289099391720742, 127, 2810253051544976678, 127, 399, 127, 127, 127, 399, 127, 399, 127, 127, 127, 399, 127, 2882310671335808342, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_1_10_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix1277 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_1_10_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix1310 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l ([3342984825249208946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_1_10_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix1311 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r ([0, 399, 3888457400860022514, 399, 127, 5, 399, 3996438195825809194, 3653385818447288762, 127, 5, 5, 399, 5, 399, 399, 399, 5, 399, 399, 399, 3734930144452679850, 399, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_1_10_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix1335 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l ([3473294583897529130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_1_10_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix1336 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r ([0, 127, 127, 127, 127, 399, 4014391038838839122, 547, 127, 127, 127, 127, 127, 3797668226553354538, 3906040619230828586, 3797562682043799914, 127, 127, 127, 127, 127, 399, 399, 399, 127, 127, 127, 127, 127, 399, 3870046980797372506, 399, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_1_10_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix1369 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_1_10_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r ([356750647703699454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_1_10_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l ([2017619379823214390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
