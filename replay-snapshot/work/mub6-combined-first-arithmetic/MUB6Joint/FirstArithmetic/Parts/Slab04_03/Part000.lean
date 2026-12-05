import MUB6Joint.FirstArithmetic.Parts.Slab04_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_3.v).add v.v) T1_4 T2_3 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_0.v).add v.v) T1_4 T2_3 T3_0 v L5

noncomputable def run_root_0_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_0.v).add T4_0.v).add v.v) T1_4 T2_3 T3_0 T4_0 v

theorem ok_root_0_0_0 : run_root_0_0 T5_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_0 ([0, 3035431923954363138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_1 : run_root_0_0 T5_1 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_2 : run_root_0_0 T5_2 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_3 : run_root_0_0 T5_3 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_4 : run_root_0_0 T5_4 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_5 : run_root_0_0 T5_5 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_6 : run_root_0_0 T5_6 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_7 : run_root_0_0 T5_7 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_8 : run_root_0_0 T5_8 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_9 : run_root_0_0 T5_9 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_9 ([1372919856726667270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_0_10 : run_root_0_0 T5_10 suffix3 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_10 ([0, 7577608040709966, 1561336307643325378, 0, 5, 5, 5, 1488654518475299090, 692445311242607610, 7515881073773306, 0, 1142792182944504330, 1624681440413227442, 1228184491122497978, 1831935327774709610, 1408311244917577586, 296524755010329002, 1098068293446539586, 21, 656777875827398042, 1237970719908828594, 539552344766018906, 7437027222165426] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_0.l T5_11.l suffix27 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_0.l T5_11.l ([4943389906193918] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_0_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_0.l T5_11.r suffix28 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_0.l T5_11.r ([896795774105923582] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_0_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_0.r T5_11.l suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_0_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_0.r T5_11.r suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_0_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_0.l T5_11.l suffix29 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_0.l T5_11.l ([0, 1353880402191719838, 1, 5, 1, 1632945421120707814, 1676890778976411646, 5, 2253966729635962446, 872206331216404022, 1, 5, 1, 1191821390500601142, 1141322796979757054, 1777420884047305750, 0, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1291014455148158142, 1, 1, 1, 5, 1, 1, 1, 1398819616125361206, 1190633588052205454] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_0_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_0.l T5_11.r suffix73 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_0.l T5_11.r ([0, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_0_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_0.r T5_11.l suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_0.r T5_11.l ([194771620404002814] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_0_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_0.r T5_11.r suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_0_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_0.l T5_11.l suffix79 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_0.l T5_11.l ([0, 869423423902428926] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_0_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_0.l T5_11.r suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_0.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_0_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_0.r T5_11.l suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_0_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_0.r T5_11.r suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_0_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_0.l T5_11.l suffix82 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_0.l T5_11.l ([0, 5, 2739898491760287134, 1497864207092161530, 1577227308161843198, 914239373003546446, 2029525933689412362, 0, 2011256611665877898, 2540917802282508286, 1488416963255344206, 17, 5, 2875129200623230606, 5, 1, 2605450828198189626, 3778528682403904718, 5, 4346923185149582686, 5, 17, 1687208441799515058, 1955893628555935742, 1114820418616695926, 1031921352577859582, 2011704795865291578, 2452115956311269166, 1561001889057741786, 1541588620094341118, 2263441087936862730, 3463276768684612990, 1542240788975459114, 2080671023297424494, 2525010007880112602, 4032027186847292830, 1984111963365448370, 2621103287625277230, 1659826307703249722, 1712229264197164694, 2657290902998493842, 2434683212337781034, 3473163715019520866, 2019736492628253050, 2585074594114009818] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_0_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_0.l T5_11.r suffix127 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_0.l T5_11.r ([0, 2395922210438295006, 3161542539397853182, 17, 17, 3526325622293170890] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_0_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_0.r T5_11.l suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_0.r T5_11.l ([1513218003918331006] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_0_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_0.r T5_11.r suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_0_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_0.l T5_11.l suffix134 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_0.l T5_11.l ([6186645743266706] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_0_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_0.l T5_11.r suffix135 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_0.l T5_11.r ([5914076587700174] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_0_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_0.r T5_11.l suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_0_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_0.r T5_11.r suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_0_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_0.l T5_11.l suffix136 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_0.l T5_11.l ([0, 1, 1061656123334991246, 1, 449044180220517830, 421098369835802622, 6090077634752246, 1345303984004406374, 0, 1, 1, 1, 1, 1, 1, 1, 1, 917417841773256006, 1, 358628595507142110, 1, 1354407493865839790, 1, 908269785064676654, 1, 1, 1, 21, 1, 1, 1, 1, 449249982780808718, 1, 7479525621554718, 1, 998812024731344222, 1, 476099953945484766, 1, 800060785425390742, 402784767839641598, 21, 7083296842001974, 521571785674595590, 349892794758569982, 6792803427560974] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_0_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_0.l T5_11.r suffix183 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_0.l T5_11.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_0_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_0.r T5_11.l suffix193 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_0.r T5_11.l ([6441938502175982] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_0_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_0.r T5_11.r suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_0.r T5_11.r ([472884484331933542] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_0_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_0.l T5_11.l suffix195 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_0.l T5_11.l ([0, 7006008686558130, 5347670023835054, 1270023716792055722, 21, 6213187824085722, 6838900302062810, 599839992319047106] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_0_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_0.l T5_11.r suffix203 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_0.l T5_11.r ([0, 1288036728094072062, 410177444851481750, 1675680332944242642] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_0_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_0.r T5_11.l suffix207 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_0_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_0.r T5_11.r suffix207 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_0_0_11_b28_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.l suffix208 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.l ([0, 512024541761903306, 1246467084351707610, 1052632075024210578, 13, 574977939163061034, 1345304907430762754, 13, 21, 25820457227787042, 989858645535627786, 683490785827494626, 124785068043410298, 340888185477445858, 1174532893288962258, 935666440353093914, 241747232305453530] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_0_0_11_b28_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.r suffix225 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.r ([0, 6671525969616038, 4529007523639118, 6222530512649230, 4634359292398982, 601735731160816830, 1043, 6671260029549862, 4845422566264646, 906828810334333266, 1576267701765777914, 1043, 1043, 501460863950617314, 1243001218249550642, 6908419270138866, 5443135528496566, 21, 5302424208428182, 7524222914116926, 1043, 6873080551660638, 5548577373662686, 96435964508014978, 806152024179661394, 5888468074416594, 508914286180829778, 1043, 1043, 6354849864981170, 472885506358184850] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_0_0_11_b28_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.l suffix256 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.l ([6882864138476590] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_0_0_11_b28_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.r suffix257 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.r ([5004529138855510] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_0_0_11_b28_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.l suffix258 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.l ([0, 5, 1426549342067497570, 5, 1043519151047449314, 5, 1696844299771058746, 5, 1372396062442003114, 1696906263188740306, 1723769651478927634, 13, 1282131092727404978, 5, 1985092521277004050, 5, 1624562710437960098, 1291652442357766650, 1142963243027798698, 980772178481912410, 692379066220682026, 1516867483452053986, 1462780187232967290, 1255544390441507386, 1097795181022812906, 1480839034275109090, 1417691968359635242, 1133903585143167314, 899492241762949570, 1715078828138698978, 1751054822796171562, 1426698953033783626, 1336477444193917362] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_0_0_11_b28_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.r suffix291 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.r ([0, 1043, 1043, 637649861520399566, 455847207783825406, 1047, 1047, 1209896919908752422, 1033024463446630398, 1043, 1043, 997551499200437050, 1414138132862479598, 1047, 1043, 1047, 1043, 1047, 1043, 16381665647533438, 5895773989646254, 1047, 1047, 764242703973096630, 546943069011566590, 1043, 1043, 1043, 1043, 1047, 1043, 1047, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_0_0_11_b28_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.l suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.l ([1061085172302093066] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_0_0_11_b28_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.r suffix325 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.r ([0, 6635869758954886, 5012351117201222, 628545695057452278, 338788630540279806, 6565320844213710, 1, 60002547934559350, 977288707581070374, 907391133791820754, 1031331929071513094, 5906241159224622, 17, 6802570291559598, 5574854285315582, 52260727498481054, 5869257264017278, 9, 9, 6310551865744250, 238698154464316550, 5879251434998578, 211676470909979610, 214030245517335598, 238847499309706862, 6222324882390018, 256853050187009238] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_0_0_11_b28_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.l suffix352 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.l ([0, 1507346876599809578] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_0_0_11_b28_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.r suffix354 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.r ([0, 2522023563015378586, 2352589843006309906, 3044441325453674138, 17, 1397378122015401250, 2116699528092923418, 1603288977919670066, 1043, 1043, 987423013112325786, 1819461811421927258, 13, 2883627570868715902, 3449765137290646174, 2630109709594989746] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_0_0_11_b28_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.l suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_0_0_11_b28_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.r suffix370 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.r ([1396124086490802386] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_0_0_11_b28_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.l suffix371 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.l ([0, 2174108173395302106, 5, 2399441682589292362, 13, 1975773533317371890, 3065887015812920386, 1742118533409543978, 1841066127262750354, 1210100505477445442, 1976358258545268594, 2165448007514855186, 1642907211443214298, 1669717900576954282, 2561171596640006998, 1, 2840909344701436822, 2308934833520694338] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_0_0_11_b28_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.r suffix389 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.r ([0, 2767615899661407850, 4039737203036333714, 1956176319352772498, 2612095572934920218, 3766280320816285422, 1043, 1047, 1043, 3600166103916651214, 4508111383861457606, 17, 3988144174562059006, 4608113821681845174, 3298257803672781842, 3922643132506506418, 1043, 1043, 1043, 1043, 1047, 1043, 1047, 1043, 3334664832281321894, 4418039305507500310, 2559161690048545446, 3062455350863459386, 3799265669180228030, 4608219233081360974, 3001196150353502918, 3751506192257766238] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_0_0_11_b28_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.l suffix421 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.l ([1380445643415271362] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_0_0_11_b28_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.r suffix422 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.r ([0, 1198766740324083890, 17, 1541669232402897194, 2242800193632364890, 770643301354986058, 13, 17, 518819954071791650, 1567260060905416818, 870773625887160490, 1059, 77176808504633778, 1378108696510933338, 13, 17, 2180533866553222110, 2720181547749668258, 1468181990475064666, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_0_0_11_b28_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.l suffix442 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.l ([7814768342325922] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_0_0_11_b28_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.r suffix443 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.l T5_11.l.r ([0, 21, 5974852500827374, 21, 7550065825184934, 6370358770749086, 21, 5983597381086478, 6688705957325186, 4818741862152914, 21, 4818699373558370, 1051, 1043, 6635697768524354, 4994466606508922, 21, 21, 6660260515458534, 21, 6881665986849210, 5601018606967490, 21, 1051, 1051, 6802363966384682, 5618525262392090] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_0_0_11_b28_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.l suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_0_0_11_b28_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.r suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_0.l.r T5_11.l.r ([5940398151453490] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_0_0_11_b28_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.l suffix472 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.l ([0, 1044051185616558658, 782824716376218394, 251180174438046626, 1309798614742080034, 1174699250299181794, 1007943142290233978, 746663857929329490, 1219753384110725386, 1044086644774279538, 809767566007343474, 404276577124227594, 1499011573455264010, 1453984295965170034, 1161100915747330410, 962845749517752810, 323642143673424850, 1053198929060960898, 819081859618052994, 287463701655591930, 900129726310390106, 548910493792737802, 21, 8047564880575058, 1228918698249558354, 1080387729801353706, 818968064518265258, 467660802476743274] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_0_0_11_b28_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.r suffix500 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.l T5_11.l.r ([0, 143251661916216750, 1051, 7409191220722902, 6299947542154862, 899979200750951654, 1047, 161006412900605342, 114852067739308030, 1051, 1043, 1051, 1043, 1047, 1047, 1047, 1047, 8072840637595014, 7152279075196878, 21, 6554707789032894, 242787511846313558, 584078794610331646, 7848437559573878, 6932420223389510, 1051, 1051, 7250895931820778, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_0_0_11_b28_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.l suffix533 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.l ([7585959143291506] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_0_0_11_b28_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.r suffix534 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.r T4_0.l.r T5_11.l.r ([0, 21, 5948344557767974, 7268325151751422, 6211918244605534, 21, 9, 6547535226383058, 5064663887178738, 21, 4923986637548386, 7004897736711090, 5310619676822870, 9, 77166066792664102, 21, 21, 6440307350392230, 21, 5583229522905954, 21, 7065989310147386, 5815939591646326, 21, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_0_0_11_b28_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.l suffix559 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.l ([0, 673864286800410050, 1035124113196193466, 1016674419768505882, 358577128856041154, 13, 7542614107645450, 566934487267546866, 332404353615230562, 21, 7392788699133706, 13, 1, 1408126947478110830, 745446892151505606] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_0_0_11_b28_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.r suffix574 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.l T5_11.l.r ([0, 636454503337723098, 1531231417956931034, 5295049858893322, 1112396507190408946, 1051, 1043, 131875423844763202, 1252008069772556066, 13, 2558122518527341278, 2433434734151008382, 3053676823930991166, 1585847609643250014, 2314857624253510662, 6275590351447450, 941620103152137834, 5826551961167538, 436856365919377154, 1051, 1051, 6204869759411938, 472885008311187274, 1271035362910105606, 2144142904665305950, 346838743564324990, 1639361515029001250, 1051, 1051, 770757650248323166, 1909682968285148118] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_0_0_11_b28_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.l suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.l ([6618887149667770] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_0_0_11_b28_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.r suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.l T4_0.l.r T5_11.l.r ([139619765260539434] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_0_0_11_b28_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.l suffix607 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.l ([0, 1454028912035108642, 1399968450654246530, 962934371805828994, 674383256321398554, 1751319014740596578, 1850424697783588618, 1354826411939993530, 1246599455310878602, 1, 2228107534513574622, 1624018254765843302, 1, 2543909263924089614, 1, 1948840377579008918, 1098420463467501386, 819311927845983946, 458724787926079370, 8065930169169722, 1472254159020365698, 1436357337689364298, 981203582067939266, 665916561445361570, 1, 1777998260603884182, 1, 1097281816593949422, 1, 2147917952283169454, 1, 1444670316030391046] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_0_0_11_b28_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.r suffix639 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.l T5_11.l.r ([0, 1051, 1043, 1051, 1043, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1055, 1055, 1055, 1055, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1055, 1055, 1055, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_0_0_11_b28_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.l suffix672 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.l ([376494770782827730] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_0_0_11_b28_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.r suffix673 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_0.r.r T4_0.l.r T5_11.l.r ([0, 5695074723383242, 1040338690149324858, 5311989595383914, 851187437281556642, 1059, 1059, 5602303698151658, 905230495505099034, 1139586626929713750, 2089677462848410922, 17, 1055, 1055, 878210319517475882, 1909533289055843890, 6099016288888786, 346784013022222402, 21, 301748051200366730, 1059, 1051, 5940407693256842, 427980524539361522, 220825846602502422, 1693360489787946162, 292829890988127250, 1396122854486627794, 1055, 1051, 455223334594008038, 1549245095830263218] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_0_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.r T4_0.l T5_11.l suffix207 = some suffix705 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.r T2_3.r T3_0.r T4_0.l T5_11.l suffix208 = some suffix705
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix352)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix258)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix256)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
            · exact ok_root_0_0_11_b28_b0
            · exact ok_root_0_0_11_b28_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix257)
            · exact ok_root_0_0_11_b28_b2
            · exact ok_root_0_0_11_b28_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
            · exact ok_root_0_0_11_b28_b4
            · exact ok_root_0_0_11_b28_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix325)
            · exact ok_root_0_0_11_b28_b6
            · exact ok_root_0_0_11_b28_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix371)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix370)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix354)
            · exact ok_root_0_0_11_b28_b8
            · exact ok_root_0_0_11_b28_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix370)
            · exact ok_root_0_0_11_b28_b10
            · exact ok_root_0_0_11_b28_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix421)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
            · exact ok_root_0_0_11_b28_b12
            · exact ok_root_0_0_11_b28_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix422)
            · exact ok_root_0_0_11_b28_b14
            · exact ok_root_0_0_11_b28_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix470)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix443)
            · exact ok_root_0_0_11_b28_b16
            · exact ok_root_0_0_11_b28_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
            · exact ok_root_0_0_11_b28_b18
            · exact ok_root_0_0_11_b28_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
            · exact ok_root_0_0_11_b28_b20
            · exact ok_root_0_0_11_b28_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
            · exact ok_root_0_0_11_b28_b22
            · exact ok_root_0_0_11_b28_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix607)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix605)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix574)
            · exact ok_root_0_0_11_b28_b24
            · exact ok_root_0_0_11_b28_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
            · exact ok_root_0_0_11_b28_b26
            · exact ok_root_0_0_11_b28_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix672)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
            · exact ok_root_0_0_11_b28_b28
            · exact ok_root_0_0_11_b28_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix673)
            · exact ok_root_0_0_11_b28_b30
            · exact ok_root_0_0_11_b28_b31

theorem ok_root_0_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_0.l T5_11.r suffix705 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_0.l T5_11.r ([0, 0, 1, 1, 1, 1, 17, 2621101539283188338, 1, 1, 1, 1, 1, 17, 1945561544108104186, 17, 17, 2278827607052614346, 2666136719673055882, 1738395910111795850, 2485993112375368870, 1468180473542478966, 0, 1, 1, 1, 1, 2729969395435843582, 1, 1, 1, 3116497180164275042, 3188554276129020626, 2332871103538457354, 3877604949876534502, 3616395772418423682, 2684151539390213122, 17, 1738931084201029630, 1, 1, 1, 2243989130329993214, 1, 1, 1, 1043, 3026424247313374002, 1972582781438622554, 1, 1043, 3499301563791285262, 1043, 2729186681058548586, 3053445888160677254, 1936554354037484822, 17, 0, 17, 2567058541516633978, 2945360738123519914, 17, 17, 3377706551274780002, 0, 3625404350080686106, 17, 17, 4363994405061146730, 3922641083682216210, 3251605469968554218, 17, 4607189188523775362, 17, 3472281619278927850, 3422741525346326714, 2657130276550285410, 1043, 3850635875452975370, 1043, 3143518314584242466, 3895620370606044442, 17, 17, 4526238443893683418, 4039857948069983954, 3526325072882718234, 17, 3350684154838948362, 0, 2413935811192092938, 17, 0, 1, 1, 1, 1, 1, 1, 1486194038787717738, 5, 1139417134250162738, 1792473533746510706, 2414066734211267282, 1288035612678003434, 1, 1, 1, 1, 1, 1, 1094723575438375634, 5, 598984852875688634, 1369636172631899058, 5, 707070797264452514, 1, 2044639631802064182, 544942129440783502, 0, 1271013647622258686, 1, 1, 1, 1839087136040210238, 1, 1, 1, 1043, 2738466189452770146, 1495200723073866746, 2206769141706996530, 1063, 3089957533935148018, 1063, 2494998950923099122, 1014770074901487438, 1, 1, 1, 1614232610214243902, 1, 1, 1, 1051, 2432581779895352210, 923357314407201982, 1918731901829380986, 1063, 2703166935653923746, 1342587268174191998, 2198086478939028502, 2702463248363158902, 1103387564631555334, 1, 0, 2287835141466216298, 17, 17, 2639247595813205930, 2873434355504511106, 2089676689494489098, 17, 2819321710447162682, 3143721466202158394, 3197711464290842282, 2648123266341639650, 1954902754447062962, 5, 1513215903183894498, 1051, 5, 1738465986891216946, 5, 5, 5, 5, 2846782726189610370, 5, 2405069417944708562, 17, 2657129846651459922, 1720381889492670506, 0, 1043, 3179819558223476930, 2377906782060959834, 2693158352090700002, 1063, 3517747468949256466, 1043, 2999402735834454322, 3544699964825269538, 3463564364844365506, 2963375068282795466, 17, 4049287565839168770, 3769949619102938834, 3386713183963051418, 3350710362914682642, 1051, 2900903999920142586, 2017803160684329098, 2468162818235431162, 1063, 3216322687152421194, 1051, 2738510359240374602, 3198247974282982786, 3243142863776642794, 2684406729134831058, 2873504776056731402, 1055, 3518020491379996426, 1051, 3116822043421570850, 3224653042661980522, 0, 1918539826671917210, 2143719515982649586, 2513014332979853618, 1774424552969165082, 17, 2729187784957548170, 1567258755353876650, 2098683176053250306, 1315057382597458114, 1783431125192792338, 2305848393840146770, 1450165079419525394, 17, 2251806198955169354, 17, 17, 2504007511749686850, 2747201565017241426, 2116698115887871706, 2666136874945829090] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_03
