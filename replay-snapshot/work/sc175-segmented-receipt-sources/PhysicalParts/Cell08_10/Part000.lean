import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_10.v).add v.v) T1_8 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3673644277832148586, 0, 17, 17, 17, 1256077692548639026, 2111122611453827554, 17, 17, 396313372508621322] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2910920742069971690, 0, 21, 0, 6820338248903402, 6415761041435338, 861440129854610734, 6855157322918538, 6424381484195406, 0, 0, 21, 21, 0, 5641782517639762, 1206972516963859686, 0, 21, 21, 4748936705722586, 21, 311705323063815662, 5807941935155594, 1171082958499589142, 0, 3326726368806659298, 3710249219070100230, 3156519026688005754, 2958862140436504902, 17, 585464939321041718, 8388563518162754, 2399277843168106842, 17, 1070826775799405482, 0, 0, 0, 0, 2380366958162259150, 21, 6970146598845162] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add v.v) T1_8 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix52 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2982784938025143374, 9, 0, 6916953254004834, 21, 7453582951753762, 0, 6952623131999178, 6424978065992394, 1685915408705526786, 0, 1541510902938368090, 2361710344528730858, 6160940325800706, 239385670832315854, 1095131172201192878, 0, 21, 6600701456649318, 6890954902866290, 6689143187909822, 21, 6442680726792962, 7365415250300198, 21, 7594383806967286, 21, 0, 1623093235259809374, 2100650768842366238, 465132999307222766, 1516176448296288254, 106093394481139710, 0, 6988038142216450, 547226934779255814, 1371456035130628802, 6451828797303530, 7515347744123618, 7915913006526238, 548524141826547502, 7172540709596198, 7287241665670302, 0, 2488065949823933442, 5, 1095795276502982102, 5, 1712911570511625406, 1984594978743000910, 5, 2425868680383438326, 502498302635048958, 2272086517935513326, 970925680580050942, 5, 6618061932980930, 6064526748196238, 6662316873263986, 582499267949035278, 0, 5, 2244265141870796222] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_1.v).add v.v) T1_8 T2_10 T3_2 T4_1 v

theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix115 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_7 ([0, 6635637418018370, 0, 21, 21, 21, 21, 21, 6828700451616002, 0, 6354703297868390, 7163384402343850, 6881995803456850, 7031864258278214, 547648010154528774] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.l suffix131 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.l ([0, 5642314716931730, 644076181923579914, 1414138305907385802, 68618320767255746, 1180171800644257354, 473256192621253022, 1756412092402934750, 563389757231523698] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.r suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.r ([1855491206784637890] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.l suffix141 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.l ([1103390068982695178] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.r suffix142 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.r ([2431951224079780010] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.l suffix143 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.l ([0, 636217009241621294, 1810957223209419922, 2188854611238904246, 977861660312077874] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.r suffix148 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.r ([2711685377562777938] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.l suffix149 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.l ([2135356601285402630] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.r suffix150 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.r ([3017419523605562874] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.l suffix151 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.l ([5277242454215298] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.r suffix152 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.r ([1170944165733100466] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.l suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.r suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.l suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.r suffix153 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.r ([1729390588078566082] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.l suffix154 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.r suffix154 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.l suffix154 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.l ([0, 21, 5773938258725474, 5835373384070746, 456053663440054694, 6451253843011434, 0, 5611888770409954, 1378233212619425458, 347, 347, 266820684354471218, 1747546077328909706, 347, 347, 21, 428501670518195882, 21, 914239425614545946, 5827341107451346, 662732831568774658, 284492035429503942, 1067361898852860750, 7158983618788070, 6407487873338518, 347, 347, 7419048069953934, 51364783174356054, 347, 347, 21, 6363489944250794, 21, 347, 21, 6328477337299274, 347, 347, 5791736579396730, 0, 347, 347, 347, 347, 347, 347, 347, 347, 464073071137272438, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 4987005921044538, 21, 5800738272086354, 21, 4864212839696114, 21, 0, 21, 21, 347, 347, 21, 21, 347, 21, 21, 6260438260001918, 0, 21, 347, 21, 21, 21, 347, 21, 21, 21, 21, 21, 347, 21, 0, 21, 7378159960309390, 347, 347, 7823109500185334, 347, 347, 347, 21, 21, 347, 347, 21, 7110707615772038, 347, 347, 21, 269642410535997326, 347, 347, 7884400682019990, 494787207532334926, 347, 347, 21, 21, 347, 21, 7849267841027334, 347, 347, 0, 21, 347, 21, 347, 21, 347, 347, 347, 347, 347, 21, 347, 21, 347, 347, 21, 347, 21, 347, 21, 347, 347, 347, 21, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 21, 21, 6653391604738706, 21, 5905475613002470] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.r suffix355 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.r ([0, 1702939831060929934, 2152956368340035954, 0, 3608164104956549306, 3432259905561376314, 5, 347, 5, 2278838213358098442, 2495028248356259234, 2513025522830284586, 2639161110222488810, 3733851564193429146, 3001343284187503750, 347, 4158231183311772082, 1020147464595840118, 5, 347, 347, 365530440540463070, 1585275177637529674, 3688938378214021562, 933115934833450510, 5, 347, 3815153619951425810, 3289046118427532122, 0, 347, 347, 347, 347, 347, 347, 2603105671521846362, 347, 3526598071944349002, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3724888010362198562, 229692256356969798, 1206972602394667426, 707276246946298934, 2612508737214094502, 1450167171209193634, 2711174298198718986, 970360907467661310, 505653594927984638, 3288547916079177198, 0, 493463059516567550, 347, 347, 741385717149605494, 5, 347, 347, 412830032652005374, 347, 3082223058954493358, 547982122071339006, 2848994720024108846, 347, 347, 1796282575053926398, 347, 347, 1949422580273151998, 3246282582937075710, 347, 347, 494637648348737534, 347, 2308967101173891070, 611757652625281022, 2192300292522582014, 347, 347, 3055579770172480862, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3482576924314705014, 6090364945001966, 4916130504289358, 6169898796822174, 2027977242293837758, 0, 347, 1873505042537253194, 347, 347, 347, 347, 347, 347, 21, 220711565290345794, 5435915060180762, 815160130263042042, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 21, 184656113678698610, 6442534245984562, 5976470424341346, 347, 347, 2278828527870934526] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.l suffix520 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.l ([0, 4986723024589694, 1207042632315553050, 76868833582624782, 1567418748118958870, 770123885192398050, 5958050577266178, 393020019030170018, 1198298645837092010, 5967117291181074, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 419598929986842814, 1531661955674362518, 5223993543071698, 21, 5180279349302922, 544943577549534250] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.r suffix569 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.r ([0, 2422996235143956266, 2720304351093163442, 3544515283933681610, 1918541098689676978, 2747202897591183386, 1117892464303098806, 3198124238776134234, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 2630495588502021394, 3432153338833635122, 905231002277210418, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 2513015416471128498, 1765418350699783706, 2648123302180030378] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_2_1_8_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l ([6486850456495618] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_2_1_8_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix650 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r ([0, 795184400244909726, 2143889318715782234, 959706524709470622, 347, 852271043801875390, 5, 1216438091773722846, 2675410170344497622, 104871417290552634, 914969595065165130, 446639214209250102, 1270094259376652958, 1162685166756512922, 617784796159095462, 1486328614116368886, 309349794089093090, 690858338108283594, 347, 347, 908315350020900510, 95, 95, 95, 6539428750227394, 6267136597592258, 5976754253772194, 347, 6495577134176074, 975249219927869582, 5906548760368362, 1051493754588522310] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_2_1_8_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix682 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l ([86804243057807758] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_2_1_8_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix683 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 1711684105163096070, 347, 347, 347, 770405806720266574, 347, 347, 347, 932561781601423534, 1882513079404200166, 347, 347, 347, 347, 347, 347, 95, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_2_1_8_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l ([402891844765721666] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_2_1_8_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix716 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r ([0, 2909632586879361302, 95, 95, 95, 95, 95, 555609611515045714, 177008176040072274, 1461453261734925898, 1225946667520877430] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_2_1_8_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix727 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l ([879692769494364166] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_1_8_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix728 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r ([0, 2909649852648341646, 2927655270381461558, 2026628319061573662, 95, 95, 347, 95, 95, 95, 2036356333651689478, 95, 536772779357704710, 1333346964123517214, 941639280847499270, 347, 1567578125220192374, 1999896794563903494] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_2_1_8_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l ([6372286331201354] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_2_1_8_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix747 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r ([140909010435172466] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_1_8_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix748 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l ([5827161020929258] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_2_1_8_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix749 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r ([464433710564574586] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_1_8_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_1_8_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix750 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r ([654451309174458194] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_2_1_8_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix751 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_2_1_8_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix751 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r ([969039178805896198] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_1_8_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix752 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l ([0, 7154716587915610, 21, 347, 7163589940033842, 6732685006731034, 95, 21, 21, 21, 21, 6679968552916834, 21, 21, 7242574350883218, 95, 7119489299888346, 95, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_2_1_8_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix774 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r ([0, 8184384750791054, 95, 95, 95, 95, 95, 95, 95, 7093221246093730, 7375247338929242, 347, 347, 7084502420560242, 511901825486850626, 6653709080786866, 95, 95, 95, 95, 95, 95, 95, 95, 95, 21, 7888910263332134, 347, 347, 7524023096240922, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_2_1_8_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix807 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l ([0, 6380936228255170, 347, 5906153900626854, 347, 6345837772363058, 347, 5835914089468598, 347, 21, 347, 21, 347, 21, 6284342371816890, 6002919304041538, 347, 21, 347, 6398433925060058, 347, 6794171699844946, 95, 6389723739845970, 347, 21, 347, 21, 347, 21, 6741455246030746, 21, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_1_8_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix840 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r ([0, 347, 95, 347, 347, 95, 95, 95, 95, 347, 347, 347, 347, 347, 95, 347, 347, 95, 95, 347, 95, 95, 95, 95, 95, 347, 347, 347, 347, 95, 95, 347, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_2_1_8_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix873 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l ([0, 95, 6662445078009618, 95, 95, 7066815770630362] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_2_1_8_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix879 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 7067004686063930, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_2_1_8_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix908 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l ([0, 6301977608361082, 95, 23762497815179654, 257663951779565654, 95, 645052538541527046, 6240447822902570, 5695374127649462, 68688688879423950, 6803036478838514, 95, 6363438556861594, 95, 95, 6328391665775534, 95, 6741515342059354, 6389757990507946, 6310713445954914, 6732796533339906, 6275632169940162] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_2_1_8_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix930 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 347, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_2_1_8_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix963 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_2_1_8_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix964 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r ([0, 21, 7014150906440194, 21, 6530589615224938, 21, 6987848484809162, 6618481784256418, 6504304381868050, 21, 21, 21, 6899870500673834, 21, 6521836446848994, 21, 21, 21, 7128371153553954, 21, 7488898853620562, 7031648603494690, 7137227317430786, 21, 21, 21, 21, 21, 7005329018673498] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_2_1_8_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l ([6503961338173210] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_1_8_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix994 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 6187679829390850, 347, 347, 347, 21, 6020631446722202, 21, 347, 21, 6011904048076346, 5827194961622234, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 21, 21, 347, 21, 6618473118791698, 21, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_1_8_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l ([6970256676259946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_1_8_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix1028 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r ([0, 6952767158405522, 6592162207938386, 6469240252135338, 1139, 6495516870539154, 7480162823048002, 7031682929719554, 95, 7462656469257018, 7014150831306970, 95, 7277895901796930, 21, 6987779748788530, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_2_1_8_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix1044 = some suffix1045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l ([6565791536502266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1045
  | decide +kernel

theorem ok_root_2_1_8_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix1045 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r ([0, 6152581356713362, 68869008307647786, 5585517412111182, 347, 1139, 140684710165361358, 1139, 5994389163128266, 13, 176581565797184478, 1139, 6680011385157530, 95, 347, 95, 6662487893473106, 95, 6205314906559834, 95, 6662402052806554, 6609728531871698, 6301934406841930, 347, 1139, 6284385162147322, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.l suffix648 = some suffix1072 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.l suffix649 = some suffix1072
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_2_1_8_b20_b0
            · exact ok_root_2_1_8_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_2_1_8_b20_b2
            · exact ok_root_2_1_8_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_2_1_8_b20_b4
            · exact ok_root_2_1_8_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_1_8_b20_b6
            · exact ok_root_2_1_8_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
            · exact ok_root_2_1_8_b20_b8
            · exact ok_root_2_1_8_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
            · exact ok_root_2_1_8_b20_b10
            · exact ok_root_2_1_8_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
            · exact ok_root_2_1_8_b20_b12
            · exact ok_root_2_1_8_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_2_1_8_b20_b14
            · exact ok_root_2_1_8_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
            · exact ok_root_2_1_8_b20_b16
            · exact ok_root_2_1_8_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_1_8_b20_b18
            · exact ok_root_2_1_8_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_2_1_8_b20_b20
            · exact ok_root_2_1_8_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_2_1_8_b20_b22
            · exact ok_root_2_1_8_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_2_1_8_b20_b24
            · exact ok_root_2_1_8_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_1_8_b20_b26
            · exact ok_root_2_1_8_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_2_1_8_b20_b28
            · exact ok_root_2_1_8_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1045)
            · exact ok_root_2_1_8_b20_b30
            · exact ok_root_2_1_8_b20_b31

theorem ok_root_2_1_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix1073 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l ([0, 5, 3725038050783966450, 5, 5, 5, 5, 2765236018315032122, 2792301184228361266, 3859970040435062282, 5, 2954448448899031926, 5, 5, 5, 347, 347, 5, 95, 5, 1469123455252233286, 5, 347, 3914329697508399202, 1964563394694511266, 5, 2404930782239864090, 4004480983641364394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_2_1_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r ([3406298218579892874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_2_1_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix1102 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l ([0, 347, 347, 347, 347, 347, 5, 347, 347, 347, 3616687733987173570, 347, 347, 2927444219983037062, 3706786200712954938, 347, 347, 347, 347, 347, 347, 95, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_2_1_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r ([3842298517385124074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_2_1_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1136 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l ([0, 5, 3125611700327523014, 95, 95, 95, 95, 5, 2729190101447676910, 5, 3071516518388536046, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_2_1_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1148 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_2_1_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1149 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l ([2528010293833896978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_1_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r ([3950631447877916618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_2_1_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l ([1315570059540478658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
