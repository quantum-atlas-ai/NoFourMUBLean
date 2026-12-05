import MUB6Joint.FirstArithmetic.Parts.Slab02_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_3.v).add v.v) T1_2 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 1354153380443938814, 35201703301095422, 0, 1705310757219999606, 962551336983862846, 0, 0, 1025861404873203366, 1345634543994682806, 0, 5, 1687533853628964150, 1696836279284538886, 2353864417138973522, 2444530428078480598, 0, 4611402431794901702, 0, 3889442312188380298, 0, 0, 9, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_1.v).add v.v) T1_2 T2_3 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix25 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([6380559666505466, 600451992938976698, 2424936799261431578] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix28 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([6424487849364170, 5021967105059666, 878209941131766290] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix31 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 1263703036061245438, 1, 7726883848634302, 21, 7445528657600502, 6891100561428222, 0, 1578787639555956734, 5, 1, 1821163760124157950, 1659368771989217278, 1613672974799208446, 17, 6961426850389718, 637966725777727382, 5, 520450760119648254, 1173085566737063638, 538403997657579518, 1150154864941080254, 5765193021304342, 429596164326522878, 860820510949744638, 2819261475460503626] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

noncomputable def run_root_1_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_1.v).add T4_3.v).add v.v) T1_2 T2_3 T3_1 T4_3 v

theorem ok_root_1_3_0 : run_root_1_3 T5_0 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_1 : run_root_1_3 T5_1 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_2 : run_root_1_3 T5_2 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_3 : run_root_1_3 T5_3 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_4 : run_root_1_3 T5_4 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_5 : run_root_1_3 T5_5 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_6 : run_root_1_3 T5_6 suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_3_7 : run_root_1_3 T5_7 suffix57 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_7 ([0, 1876262773499895806, 1, 1975183823784804350, 1911640560675659774, 2587470148240707582, 845475355752931214, 764137506047426558, 827478823280418814, 1948839202952162678, 673801827578224638, 1795584127019552766] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_1_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.l T4_3.l T5_8.l suffix70 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.l T4_3.l T5_8.l ([2146337700393787310] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_1_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.l T4_3.l T5_8.r suffix71 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.l T4_3.l T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.l T4_3.r T5_8.l suffix72 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.l T4_3.r T5_8.l ([2605722145325588278] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.l T4_3.r T5_8.r suffix73 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.l T4_3.r T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_3_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.r T4_3.l T5_8.l suffix74 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.r T4_3.l T5_8.l ([2173007128405639166] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_3_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.r T4_3.l T5_8.r suffix75 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.r T4_3.l T5_8.r ([2407088584289976318] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_1_3_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.r T4_3.r T5_8.l suffix76 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_1.r T4_3.r T5_8.l ([2713552891691524094] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_3_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.r T4_3.r T5_8.r suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_1.r T4_3.r T5_8.r ([2839653535371501566] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_1_3_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.l T4_3.l T5_8.l suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.l T4_3.l T5_8.l ([2218122872613208062] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_1_3_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.l T4_3.l T5_8.r suffix79 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.l T4_3.l T5_8.r ([2569139761033920510] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_1_3_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.l T4_3.r T5_8.l suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.l T4_3.r T5_8.l ([2731735368063123454] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_1_3_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.l T4_3.r T5_8.r suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.l T4_3.r T5_8.r ([2992812119499497470] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_1_3_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.r T4_3.l T5_8.l suffix82 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.r T4_3.l T5_8.l ([0, 1, 1, 1, 1, 1, 1, 2010578920424865790, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_1_3_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.r T4_3.l T5_8.r suffix91 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.r T4_3.l T5_8.r ([2514357307811905534] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_1_3_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.r T4_3.r T5_8.l suffix92 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_1.r T4_3.r T5_8.l ([2749282981625126910] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_1_3_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.r T4_3.r T5_8.r suffix93 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_1.r T4_3.r T5_8.r ([2974234153228673022] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_1_3_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.l T4_3.l T5_8.l suffix94 = some suffix108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.l T4_3.l T5_8.l ([0, 5, 5, 1151359065499377662, 5, 5, 5, 719444745977430014, 5, 5, 665190281259499518, 5, 1115800704854794214, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix108
  | decide +kernel

theorem ok_root_1_3_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.l T4_3.l T5_8.r suffix108 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.l T4_3.l T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_1_3_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.l T4_3.r T5_8.l suffix109 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.l T4_3.r T5_8.l ([2200670978424446366] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_1_3_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.l T4_3.r T5_8.r suffix110 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.l T4_3.r T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_1_3_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.r T4_3.l T5_8.l suffix111 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.r T4_3.l T5_8.l ([0, 1, 1, 1, 5, 1, 1, 1, 601955027032326142, 899043069108690942, 1052560971027070974, 5, 1, 1389978790691610518] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_1_3_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.r T4_3.l T5_8.r suffix125 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.r T4_3.l T5_8.r ([0, 5, 5, 1, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_1_3_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.r T4_3.r T5_8.l suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_1.r T4_3.r T5_8.l ([2308589685661769414] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_1_3_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.r T4_3.r T5_8.r suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_1.r T4_3.r T5_8.r ([2614702416133627262] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_1_3_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.l T4_3.l T5_8.l suffix134 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.l T4_3.l T5_8.l ([0, 1245934910444175358, 1470938996006911998, 9, 5, 1142140901415067646, 1371613376442384382, 1516194606524940286, 1786234662633488382, 1191416760168902654, 1425296120796192766, 9, 1876007823688212478, 710288193098334206, 989335542980157390, 1165534307738181630, 1669607449994206814, 628968150222372862, 889965891423526910, 1070654984494186494, 1462257029119745894, 9, 1714617598165155566, 646710066993491966, 898568753460740094, 1115515307328241662, 1462037581260021758] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_1_3_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.l T4_3.l T5_8.r suffix161 = some suffix173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.l T4_3.l T5_8.r ([0, 5, 5, 2289925736645115902, 5, 5, 5, 5, 5, 1226751362625224702, 2146074517749898702, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix173
  | decide +kernel

theorem ok_root_1_3_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.l T4_3.r T5_8.l suffix173 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.l T4_3.r T5_8.l ([0, 1975869382261686270, 5, 9, 1625006451590471678, 2120063632925531726, 2489434044870786166, 9, 2291165611319336558, 2975909996758162478] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_1_3_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.l T4_3.r T5_8.r suffix183 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.l T4_3.r T5_8.r ([0, 5, 5, 2984280081544780802, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_1_3_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.r T4_3.l T5_8.l suffix188 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.r T4_3.l T5_8.l ([0, 1, 1290293380781694974, 1, 1704905772150095870, 1, 1, 1, 1, 1069546805816061950, 1325891362248114174, 1461667634353385470, 1758570967158554622, 1, 1244474613926260734, 1, 1677136506479706110, 538649729958666238, 817626642322448382, 980318864749985790, 1317895348894679038, 1, 754303410027192318, 1, 1254545586670379006, 520301277143551998, 799119928606990334, 989062416888352766, 0, 925739317611220990, 1087631521622269950, 1200810536461324286, 1434813085306912766, 844568915602608126, 997427502019293182, 1115110107933519870, 1317561045363843070, 907390916339888126, 1060161623384649726, 9, 1407316863063838718, 817195718620671998, 969948816324710398, 1078720962756251646, 1281040031738687486, 736720070479433726, 889613884242952190, 1043378012119199742, 1281936954371981310, 655532054814134270, 808399454549794814, 944149175368544254, 1164649695734874110, 691306129599950846, 835052105350205438, 997955317979017214, 1227348860025999358, 601102110034694142, 735823260026392574, 889719286310506494, 571, 393883691179651070, 708678328756809726, 871634304949866494, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 879718417066143742, 1, 1181776010657894398, 1, 1, 1, 1, 1, 727193825236234238, 862943541789356030, 1069889257076457470, 1, 1, 1, 1, 519905306904047614, 654591238184914942, 790472857407344638, 571, 1, 573359224929185790, 1, 888962703087308798] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_1_3_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.r T4_3.l T5_8.r suffix285 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.r T4_3.l T5_8.r ([0, 1569199945901342718, 5, 5, 1, 1992546570272382974, 5, 1622610071647846398, 2172400854798581758, 17, 2090878394572652542, 17, 1191082432929996694, 5, 1903011302691839486, 5, 1087165235615432702, 5, 1767621641619119886, 5, 1131718064820625406, 1846880165527821870, 0, 1307965010727280638, 5, 5, 5, 1208736173926350846, 5, 1650493269798658046, 5, 1280319293662400510, 1794098974983946238, 2567702695406370726, 1172061267437064190, 17, 1631740501437779966, 2324138648221868030, 1123440640269893630, 5, 1777060286688141062, 5, 1015186969103720446, 5, 1551660291635290062, 5, 1059607951059275774, 1648818838613720678, 1695134373034713086, 2775149522068708502, 942342639734411262, 1387196644214923102, 571, 2495372105940475358, 2802456186199219066, 1059224806874660862, 17, 0, 1113993361746599934, 1397161741561233406, 1524190024391163902, 5, 1, 17, 1, 1919649053436551070, 1077300854540038142, 17, 1496394855311642622, 2125707277024985038, 17, 1388048833884459006, 17, 924938917517074430, 1235040977316511742, 1398300238346870782, 2145466571185724702, 843706891317780478, 1131273313541390334, 1280977778136899582, 1983037806116609494, 843078575703986174, 1306052351404998406, 571, 2215779184436059718, 752804135896961022, 17, 1198924003831517182, 2044641935037783462, 2792556033812208862] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_1_3_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.r T4_3.r T5_8.l suffix375 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_1.r T4_3.r T5_8.l ([0, 1885568365314572286, 2209642795139006462, 1, 1, 2804257438080434174, 9, 2317421588532445182, 2939331143277747926, 1, 2244985342150070270, 2984102569918541822, 1534634988673703934, 1984796996883455846, 2732794035478470350, 1471324671542296574, 1903485458130853886, 2741677286708363262, 1597514116544769998, 0, 1561520418124287998, 1912748438521978878, 9, 2561939135846014870, 1444285970392403966, 1768439573576843262, 1868120867591983102, 2381619014519922686, 9, 1957230572616421094, 9, 1434900847922933702, 1740908231268855806, 9, 2371930538586287734, 1435705390020886526, 1859122920123768830, 1985619043722059598, 2661510617076080374, 1318431342732492798, 1687726452424171518, 1805413305839083518, 2445188044051980230, 1543268662416895670, 1903495214573752014, 9, 2597537087516544238, 1264001496481607678, 571, 1858845550608756350, 2435433717411466870, 2363288076544421278, 3011938252611190326, 1480077015344631806, 0, 1, 1651143518871863294, 1, 2228258918399238142, 1, 1, 1, 1, 1, 1614587376604434430, 1750442525972959118, 2218720018568646654, 1, 1, 1, 1, 1219184888067936254, 1552371993008390142, 1679110026164068350, 2246756732946743294, 1, 1, 1, 2084327864936988670, 1151226642226049022, 571, 1624689001692188670, 575, 1, 575, 1, 575, 2291291282063699926, 3065764960749506558] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_1_3_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.r T4_3.r T5_8.r suffix464 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_1.r T4_3.r T5_8.r ([0, 5, 2596388950184566694, 2911456995292897278, 2838897509190361086, 3806260957202619974, 3888868432481370110, 5, 5, 5, 2479576715018378718, 5, 5, 0, 5, 5, 5, 2344671567939641182, 5, 5, 21, 2632445383401996110, 21, 21, 2406939779524190206, 3662551264757030198, 3511261967803801214, 5, 5, 5, 5, 2407950378185268590, 5, 5, 5, 2939165233001799398, 3942702146343934130, 4160690623873055586, 21, 571, 3789157332303223202, 3962259183922846894, 4609849303891113626, 3609259534834473314, 4015937367822048262, 21, 0, 2173297107576831998, 5, 2993619883800927750, 5, 1, 2794045777272380678, 2894329259793325742, 5, 2208455683375775742, 3562812143311003198, 3461396547504668670, 21, 2054990008457121790, 3296641991206854198, 3217726784292978686, 4608485420417006194, 2227612690417720862, 5, 3020839162241621038, 5, 2056247000386510550, 2839415767739407178, 2903582548258987214, 5, 571, 3653525710305237642, 571, 4609505861696681762, 571, 3544752889794665346, 575, 4609074385670879138, 3878762514229500490, 4501964135449239102, 4609206601294108714] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_1_3_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_1.v).add T4_3.v).add T5_8.v) T1_2 T2_3 T3_1 T4_3 T5_8 suffix69 = some suffix546 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_3 T3_1 T4_3 T5_8 suffix70 = some suffix546
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix74)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_1_3_8_b0
            · exact ok_root_1_3_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix73)
            · exact ok_root_1_3_8_b2
            · exact ok_root_1_3_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix75)
            · exact ok_root_1_3_8_b4
            · exact ok_root_1_3_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_1_3_8_b6
            · exact ok_root_1_3_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix80)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_1_3_8_b8
            · exact ok_root_1_3_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix81)
            · exact ok_root_1_3_8_b10
            · exact ok_root_1_3_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix92)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
            · exact ok_root_1_3_8_b12
            · exact ok_root_1_3_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_1_3_8_b14
            · exact ok_root_1_3_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix108)
            · exact ok_root_1_3_8_b16
            · exact ok_root_1_3_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix110)
            · exact ok_root_1_3_8_b18
            · exact ok_root_1_3_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_1_3_8_b20
            · exact ok_root_1_3_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix133)
            · exact ok_root_1_3_8_b22
            · exact ok_root_1_3_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix188)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix173)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix161)
            · exact ok_root_1_3_8_b24
            · exact ok_root_1_3_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_1_3_8_b26
            · exact ok_root_1_3_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix375)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix285)
            · exact ok_root_1_3_8_b28
            · exact ok_root_1_3_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
            · exact ok_root_1_3_8_b30
            · exact ok_root_1_3_8_b31

theorem ok_root_1_3_9 : run_root_1_3 T5_9 suffix546 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_9 ([0, 5, 5, 3324367775102671194, 3789165699419609402] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_1_3_10 : run_root_1_3 T5_10 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_1_3_11 : run_root_1_3 T5_11 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix57 = some suffix551 := by
  have h12 : allH [] run_root_1_3 suffix551 = some suffix551 := rfl
  have h11 := prepend (f := run_root_1_3) ok_root_1_3_11 h12
  have h10 := prepend (f := run_root_1_3) ok_root_1_3_10 h11
  have h9 := prepend (f := run_root_1_3) ok_root_1_3_9 h10
  have h8 := prepend (f := run_root_1_3) ok_root_1_3_8 h9
  have h7 := prepend (f := run_root_1_3) ok_root_1_3_7 h8
  have h6 := prepend (f := run_root_1_3) ok_root_1_3_6 h7
  have h5 := prepend (f := run_root_1_3) ok_root_1_3_5 h6
  have h4 := prepend (f := run_root_1_3) ok_root_1_3_4 h5
  have h3 := prepend (f := run_root_1_3) ok_root_1_3_3 h4
  have h2 := prepend (f := run_root_1_3) ok_root_1_3_2 h3
  have h1 := prepend (f := run_root_1_3) ok_root_1_3_1 h2
  have h0 := prepend (f := run_root_1_3) ok_root_1_3_0 h1
  exact h0

theorem ok_root_1_4 : run_root_1 T4_4 suffix551 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 0, 3682608275419750398, 3898306563558874766, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix556 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix556 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix556 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix556 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix557 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([9, 2470746483253398258, 1948601850174893118] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix560 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([506206353197993198, 8074397359074178, 7040920064918006] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix25 = some suffix563 := by
  have h12 : allH [] run_root_1 suffix563 = some suffix563 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix563 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([5637923997142550, 6917180787017298, 826089473129264802, 2334636511665854506, 21, 149252105400011474, 1540371809131526586, 0, 0, 347787844004417534, 1013317903498530710, 0, 0, 1, 1, 0, 1, 1, 1, 2848369785304563710, 1, 2540731980959449086, 2892895873976692734, 3000744865254326270, 1587626812006236158, 2055798743071989710, 13, 2767639278308564886, 0, 1, 1, 1, 1, 1, 1, 1, 1, 636224730521980926, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1050828365114089470, 1659174319034613758, 1013739978289623038, 1721077132941910014, 2657130861875133622, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3020191321388904446, 1, 13, 0, 1, 2811351968986914814, 3879306079474175998, 2479294647772389230, 0, 1, 1, 1, 1, 17, 1, 4607847176218376922, 1, 1, 2731047678770158578, 1, 3537894784741939658, 1, 3053793360265916414, 3170725130565860226, 3361858239078809598, 4401451037186570282, 1, 2837476195708173114, 1, 3833795251308320906, 4255986460580338586, 3870764721641819374, 4608721931947948202, 2810814098677592062, 13, 1, 3117524490211217214, 0, 3179548349930773146, 4607610076952451906, 0, 0, 13, 3627614322027842926, 13, 0, 9, 0, 746550798793533778, 0, 0, 7340003229663870] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix712 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2702859442241810430, 0, 2569162856556505986, 0, 1840837556166098438, 0, 13, 2281724127670025162, 2749825810023951670, 0, 0, 2498508468956691458, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_4.v).add v.v) T1_2 T2_3 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix726 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix726 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix726 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix726 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix726 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([357544025554681166, 1703794429149199606] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix728 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 656232954082476030, 6853927495949838, 1, 1, 1, 0, 1722618067587472582, 0, 1, 1471696326671195998, 13, 1, 1452366905380371966, 746041295876349950, 1578845926342884822, 1, 2434767349681118518, 1, 1, 1, 2073670139009318798, 1, 13, 1, 2218286705338248878, 0, 13, 2820977407060106066, 0, 6572289050640342, 654439025016307358, 5913407512583614, 4862043039210998, 1, 1432704403323371518, 17, 1, 700204427816792062, 5626831263510222, 1, 1613784756475211774, 1, 869500172116447230, 0, 1964515445423733330, 1351086144891779618, 2576064070381468674, 2073450239086103354, 2622040570648415550, 2008611441785285710, 1, 2865960909848145918, 2884054190239116590, 2630275409263906814, 3062453418588417510, 2353535432075013662, 1308181933764456446, 2217697368179453174, 3145553368862437374, 13, 2910496539485618174, 3225417745320734718, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_4.v).add T4_6.v).add v.v) T1_2 T2_3 T3_4 T4_6 v

theorem ok_root_4_6_0 : run_root_4_6 T5_0 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_1 : run_root_4_6 T5_1 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix792 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_7 ([0, 1471583665383230654, 1994010645316045378, 7584646366772918, 1219506331063872330, 2488750917439065590, 2037388947991760894, 2201201862143754238, 746289447930363902, 1678675823386696742, 3200152225020198910, 1, 2839751022589517006] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_4_6_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.l T4_6.l T5_8.l suffix806 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.l T4_6.l T5_8.l ([0, 1876968504418311358, 2381529030286031878, 2138125094657870610, 2579618067347855826, 1228252542336867838, 0, 1687725055581379862, 2552560228792916642, 1975938230388857746, 2750736934584752410, 989095809674583614, 2002062039018633786, 1507142034634685470, 559, 1894547869985348830, 2669183700431575818, 2110764941801700242, 2786348299437111698, 1362534213810159070, 2217821709417839322, 1750046332421397526, 2506430652098681234, 1625680722753343350, 13, 1967849368155909494, 2913472722240121290, 917868600963633150, 2137995968164727626, 1255973115963158222, 559, 1841414086536662894, 13, 2138493967923744046, 3093528745842879178, 1237189119829643262, 2335837691908783278, 1615689748128181846, 2813883356338764746, 1759739446542920586, 0, 2174070492001921674, 2849763886699386898, 9, 2921786639962429290, 1849494985900178114, 559, 2083735080520387026, 2768325929468286674, 9, 2849434282319067306, 9, 2011378410729822954, 2686821279985023082, 9, 2795048623278380970, 2228821188902644658, 3211062381248186546, 2408807196510341762, 3282953459244599194, 1769216867406867526, 559, 2093370805288774330, 3120604258096768746, 2327531211085835194, 3201571809034717554, 9, 3201414033410992234, 1984967694753573958, 579, 2219141913165458170, 3093020088336140298, 2191926011081231582, 2678331559864802438, 2768439617252166282, 1804264934413962790, 0, 2038381806422768806, 2713806752779516706, 2209606802300996498, 2786014339959978474, 1641476121888750974, 2388606960539794258, 1929944164350491654, 2596177472671930890, 1, 2505419333396593562, 2064858750794243066, 2640984976685390426, 2030037977751359142, 13, 2246176043644349662, 3093054194671594306, 1, 2560551479571684998, 1858457826732273118, 579, 1, 2317921608308305046, 3002503304680811338, 1, 2695088297461145262, 2029260575785930094, 2839670404316118002, 2146706104307608554, 0, 2831147402494351650, 9, 2713561583161055490, 9, 2722357813622159738, 2390269559315139506, 3101991660837128674, 3101939292300773634, 2128744430816586806, 579, 9, 3029543357919275226, 2218543899099188246, 2911974709865179746, 2957160506008054122, 1841703971118026678, 13, 2904720609003506586, 1161221344892137470, 0, 13, 2166227294339296606, 1220154593658802174, 13, 1508701860533907214, 2616103206808783442, 13, 2265306502868389486, 13, 1480950307559673854, 13, 1679610145100320766, 2805131245495331690, 1868989694307048998, 13, 13, 1977076102241689422, 13, 1571436569773059662, 0, 2373393263401536566, 3193047812151044386, 17, 3328156230112446498, 1877997484838071630, 2976875038887160106, 2175235433546058722, 3202055552370362306, 2481479714135035182, 3355177398304410114, 2643539318288444418, 3467767861074438386, 2004098359724961470, 3247090981624375922, 2319183675857259702, 3445249983246895314, 2130198841684360406, 2994862972763478450, 17, 3184040948724889730, 2607580307176447174, 13, 2247292491798273502, 3174998161496701602, 2472472824993537182, 3355177777204132186, 2273566110947692454, 2786606672605908262, 3147387618319486086, 1831699455198441470, 0, 13, 2355316973725626254, 13, 1, 13, 1877302696241541118, 2994106507430972614, 1, 2408727365952851606, 13, 1, 13, 1, 3200999410597219982, 13, 1, 2084942779557470206, 13, 1, 1, 13, 2183310667461521022, 0, 2535180128088886622, 3521810558126746394, 2643073421711166450, 3593833534409542122, 2165682953447583382, 3539780933154171958, 2399720995626536086, 3593675436663269906, 2534705469778398454, 3426769185020201882, 2273233117837823470, 3381346401171623030, 2444343790276750438, 3336240693283719818, 2679637943748894110, 13, 2337364535402938150, 3346099762545245130, 2571552097917730238, 3530818196569922162, 2409219999161761790, 3512653783291780398, 2652564234282368750, 3710962198169451466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_4_6_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_4.l T4_6.l T5_8.r suffix1030 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_4.l T4_6.l T5_8.r ([0, 13, 3485157195312354946, 0, 13, 3926026174475285514, 3289668797207671970, 13, 3600804534026236694, 4140902333438922758, 13, 4087861228897039586, 3370329330671416754, 3654443435374408786, 4419756108554104838, 13, 13, 3673565112077943874, 13, 13, 13, 3988509222360827090, 13, 13, 0, 4394875704336970262, 4187631703889146414, 3898411896960709022, 4078107432989200390, 4168971252389638214, 4024258060442767366, 4124110503381095442, 21, 3916039546222932750, 4321037981347950598, 4132564489373430278, 21, 4061741094238004242, 4575652905719947806, 4304592426849231278, 4330783370421796870, 4602147124840226822, 4231810186608123910, 4295822721279616178, 4611409255347356502, 4610516263845909126, 4609786644792033286, 4610732437632217526, 4483862249121374214, 4078370830499065862, 0, 3379002630268253882, 3618071895380850074, 13, 13, 4339367780252267946, 13, 3996082658025920626, 4609020936023127778, 0, 3852637582319940754, 21, 21, 4610032847556015138, 21, 4610350090550448974, 21, 13, 0, 4215276898417812498, 3854390794733110378, 13, 4422354520774410798, 4538542518045515782, 13, 4413417689458615474, 4115467631448450306, 13, 4611303540627489574, 4610411116124463286, 13, 4043990580169782410, 13, 4269144173057783066, 13, 13, 3281153809910696562, 0, 13, 4376482895353398722, 13, 4610951979888084090, 21, 4610393049957271250, 21, 13, 4485264178277881306, 21, 13, 4611189139961591506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_4_6_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.l T4_6.r T5_8.l suffix1130 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.l T4_6.r T5_8.l ([0, 9, 0, 9, 9, 2885472485316417098, 9, 9, 9, 3300757219672917730, 2309473416226818482, 3201502389478344210, 9, 3282470709215520122, 9, 9, 3147028425909897018, 9, 9, 2858336521162492146, 2066639667572231018, 3012905187273525346, 3201889993096021530, 2462499175382412282, 3354422604107197010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_4_6_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_4.l T4_6.r T5_8.r suffix1155 = some suffix1162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_4.l T4_6.r T5_8.r ([0, 4043543389423693982, 1, 4024750880278549618, 4611664703865749654, 4214962141035094022, 4610715227990369522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1162
  | decide +kernel

theorem ok_root_4_6_8_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_8.l.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.l T5_8.l.l suffix1163 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_8.l.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.l T5_8.l.l ([7109219156901854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_4_6_8_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_8.l.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.l T5_8.l.r suffix1164 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_8.l.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.l T5_8.l.r ([0, 222508280209997518, 559, 559, 559, 5540113870044622, 941778345887005202, 140898979729636670, 1270910682988017866, 564403834344963894, 1703378704987585178, 1159354068544142606, 559, 113125384966373086, 1216111092397243042, 446787697013423582, 1522743014932347266, 196277627226345470, 682154612655791622, 559, 559, 6203686920334998, 5046503579909374, 559, 559, 628227641889935358, 583, 579, 559, 23760945980432382, 1427646329323376194, 583, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_4_6_8_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_8.l.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.r T5_8.l.l suffix1197 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_8.l.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.l.r T5_8.l.l ([0, 736895458901642718, 952945018403929334, 9, 1317842149926996954, 69984911547834110, 204802663659290142, 772493608140127382, 9, 1236478332421291222, 9, 645961921684880862, 1096576868040162438, 395096704445583246, 593254907661414126, 854455096114105878, 1106674138584001830, 7303695350468494, 7145357094752062, 187650076106690366, 340649309545246294, 764154439507857174, 980247927935553166, 9, 1381138715055238406, 196305466134450174, 205075222341947390, 592762953517280982, 790745423851236894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_03
