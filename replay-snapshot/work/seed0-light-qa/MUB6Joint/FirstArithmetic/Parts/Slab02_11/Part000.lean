import MUB6Joint.FirstArithmetic.Parts.Slab02_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_11.v).add v.v) T1_2 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 8715731676093962, 8643803143663262, 3120728906684963910, 2714927869620256766, 2705746015528426862] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 21, 21, 21, 21, 21, 0, 21, 0, 0, 0, 7874643627887546, 7975850186951466, 7760337536068402, 7848349963987650, 8301124749744970, 8344461694684510, 8520366417218710, 8142160363367590, 8274110373817346, 8730909799722270, 7804524058880762, 21, 7628662520973930, 8099141266725442, 7874283404028906, 7984277499685754, 8441235931540502, 0, 7874849811581570, 8556279764302658, 8379663523654514, 81061088123014310, 0, 21, 21, 7849105152428914, 21, 21, 21, 21, 21, 7884470177106618, 21, 21, 7664404760439522, 0, 8389875333073618, 9, 17, 8609451366534238, 17, 17, 17, 17, 458829097085856570, 8098678265293578, 8810654507461634, 729580228881239086, 0, 0, 17, 17, 3236769549747493998] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_2.v).add v.v) T1_2 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix71 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 0, 21, 21, 0, 21, 21, 6653121147775618, 21, 5347515732601690] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_2.v).add T4_4.v).add v.v) T1_2 T2_11 T3_2 T4_4 v

theorem ok_root_2_4_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_0.l suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_4_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_0.r suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_4_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_0.l suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_4_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_0.r suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_4_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_0.l suffix82 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_0.l ([2531030241366486694] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_4_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_0.r suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_4_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_0.l suffix83 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_0.l ([4077174284725710710] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_0.r suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_0.l suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_0.r suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_0.l suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_0.r suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_0.l suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_0.r suffix84 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_4_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_0.l suffix84 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_0.l ([2714192837836442442] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_2_4_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_0.r suffix85 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_2_4_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_0.l suffix85 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_0.l ([0, 547517203941371670] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_2_4_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_0.r suffix87 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_2_4_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_0.l suffix87 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_0.l ([0, 1894435474984725434, 1089130897985449726, 2426646446252616610] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_2_4_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_0.r suffix91 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_2_4_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_0.l suffix91 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_0.l ([0, 1140689266233085950, 2062655579929747054, 2594555169604243454, 203374464209776486, 0, 1133485386028945118, 420394776339140606, 1181784441109172222, 1569894427405356910, 1, 537998050252058622, 7384179583516574, 791586777877528262, 24035046940839934, 493218596601282558, 835035097078132638, 1362923599837167470, 7889602564612046, 6459689132076726, 60723026774323198, 502761884958228478, 2064130483353096190, 1486195760623193270, 1954570293231537838, 0, 17, 960311816718823422, 1630309852485304198, 1829642616827375614, 17, 17, 17, 17, 779841758143721470, 1032909846349058046, 17, 17, 17, 17, 725817816943734782, 663, 1721122318301294590, 17, 17, 17, 17, 17, 77910301429960702, 302135782160723966, 699521316873940990, 17, 17, 17, 17, 0, 2055886950658707422, 2414630683234086910, 1105188850127036414, 2064825099722989566, 17, 2612095520157331302, 2784890321347047422, 1051716880845062142, 1315920325960609790, 6503677440946102, 662124564752592894, 1658158790393368574] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_2_4_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_0.r suffix159 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_0.r ([0, 3518172175398764542] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_2_4_0_b22_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l suffix162 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l ([2271883630524263718] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_2_4_0_b22_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r suffix163 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_2_4_0_b22_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l suffix163 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_2_4_0_b22_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r suffix163 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_2_4_0_b22_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l suffix163 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l ([3224592176612401070] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_2_4_0_b22_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r suffix164 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r ([3333923309320203878] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_0_b22_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l suffix165 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l ([3672062081625381858] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_4_0_b22_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_4_0_b22_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l suffix166 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l ([1668954463947943934] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_2_4_0_b22_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r suffix167 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_2_4_0_b22_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l suffix167 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l ([2840382359569427790] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_2_4_0_b22_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r suffix168 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_2_4_0_b22_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l suffix168 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l ([2424071919456485374] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_2_4_0_b22_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r suffix169 = some suffix170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r ([2929082153661231102] ++ tail) = some tail from by
      intro tail
      rfl) suffix170
  | decide +kernel

theorem ok_root_2_4_0_b22_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l suffix170 = some suffix171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l ([3442843590491020598] ++ tail) = some tail from by
      intro tail
      rfl) suffix171
  | decide +kernel

theorem ok_root_2_4_0_b22_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r suffix171 = some suffix172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r ([3816994202620595846] ++ tail) = some tail from by
      intro tail
      rfl) suffix172
  | decide +kernel

theorem ok_root_2_4_0_b22_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l suffix172 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l ([0, 9, 2443310790513028134, 9, 9, 1435555856205442630, 9, 1434653784334053374, 1786497616781913830, 2659931589255424986, 9, 2138109336421198546, 663, 2561038481205152538, 3236419657550383146, 9, 1107260242704211478, 1571209954412076406, 2327541510416255642, 9, 663, 1552632545819860694, 663, 2678492187344784114] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_4_0_b22_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r ([2830453928483228806] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_2_4_0_b22_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l suffix197 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l ([0, 9, 3362889367627655202, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_4_0_b22_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_4_0_b22_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l suffix201 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l ([0, 3098931397855673702, 2920155428562980006, 3735113000394635642, 3434049347861129730, 17, 3535331583579774150, 4040112750884550810, 4283887637594200570, 1829232611096453118, 2001473537917505534, 3289124055939775694, 3055816944179285094, 17, 2459014811413594110, 3450070371825351394, 3770300675599105310, 663, 663, 663, 3699780005256317018, 663, 663, 4472080830708807098, 4607919040394196786, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_2_4_0_b22_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r suffix234 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r ([0, 2857835195399400502, 3406077557302426918, 3172893294491749494, 3762495134893075034, 2191486902213889918, 2957248166290066462, 2514426017749037054, 3465248226522782974, 3227279056611814526, 3019991960537074522, 9, 9, 3914506044816362442, 3465513737104632722, 4167661493236074650, 3745044442250291546, 2110555158416981902, 2345291931645165110, 3065458407023233866, 9, 667, 2722569203362263038, 667, 3452459768124107682] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_2_4_0_b22_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l suffix259 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l ([0, 9, 4590272982651238098, 4365757290577942530, 3843788132683495794, 3528993894906530306, 9, 4184904563637090490, 4302618277734775298, 4608898168409454362, 21, 4357252370567988554, 9, 4608327707035923562, 4608873175868110258, 663, 3745272840021469298, 4384748416189506954, 9, 4608032488323503594, 4608740727675156346, 4608942900887573698, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_2_4_0_b22_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r suffix282 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r ([0, 3807944053617605226, 9, 9, 4150174267602471114, 3754376658860263810, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_2_4_0_b22_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l suffix289 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l ([0, 1, 1859131148754300310, 835692429572165630, 1948591117052677966, 2138076862174203470, 1192818074543812606, 1327006262413742078, 206566517293711358, 1580401386289306950, 1877638927335873790, 663, 710401928362426366, 663, 1940319585564683798, 8073509327208358, 702454442997858302, 1143912802336178046, 7215495725068238, 671, 1134183842921103358] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_4_0_b22_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r suffix310 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r ([2452705258494648318] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_2_4_0_b22_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l suffix311 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l ([0, 9, 2966510057105763194, 9, 9, 2345668892336000238, 9, 2561422988153548350, 2570619762969284014, 3309020586426673954, 9, 2615964902398364234, 9, 671, 2903922324788619954, 3547804726380947474, 9, 2157002197476461686, 2283059118246706286, 2958369925847697906, 671, 2444950720694480206, 3372427819977091546, 3201344102752594546] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_2_4_0_b22_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r ([3326745894981192830] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_4_0_b22_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l suffix336 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l ([0, 1068638794874195966, 1272075022732955646, 2307382802912976894, 2389380393845190654, 17, 1540993031907377150, 2729432361098804606, 2820111051234541566, 627558693615456254, 1551024503108128766, 1686818887328813054, 17, 1918933670265921430, 1946830770705473534, 663, 663, 663, 663, 675, 667, 675, 667, 96134728362274814, 385024965563731966, 671, 671, 346809653632036862, 572922234924994558, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_4_0_b22_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r suffix367 = some suffix379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r ([0, 2462062909784805110, 2794246534218153982, 1191802899811729406, 2381262909814845158, 2498695244196863470, 667, 667, 2858256935417221022, 1543505221572947966, 667, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix379
  | decide +kernel

theorem ok_root_2_4_0_b22_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l suffix379 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l ([0, 3591603346873121846, 3290416952764124190, 4024380160176675170, 9, 3707496108457458394, 3825218549916105814, 4311633698236578002, 4384236649378945546, 2848526769377861110, 2912289707061604206, 3682106116402395938, 3583458233453292498, 3000611218701040694, 3028204561924201838, 3645188914890201634, 3681675108230200106, 671, 671, 4348833431508961058, 3880732131397650554, 675, 667, 4608827920469268026, 4609399794710026154, 671, 671, 671, 3745834720527985290, 671, 671, 679, 4393217460832279082] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_2_4_0_b22_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r suffix412 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r ([0, 3128639566381476858, 3627860996928961734, 3353660853003553902, 3925362618334771834, 2822614182944665190, 3363019792899894226, 3082951444235558566, 1, 3736263660946947118, 3538519071511981134, 3218896903946939170, 9, 9, 667, 3538388233922513818, 4222653520054741226, 21, 2786898398846348838, 2760079386099264902, 3462315051621206770, 9, 667, 3146873596632821494, 4141728777055628106, 3709788365682486138] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_2_4_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_0.l suffix161 = some suffix438 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.r T2_11.l T3_2.r T4_4.r T5_0.l suffix162 = some suffix438
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix172)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix166)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
            · exact ok_root_2_4_0_b22_b0
            · exact ok_root_2_4_0_b22_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
            · exact ok_root_2_4_0_b22_b2
            · exact ok_root_2_4_0_b22_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix165)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix164)
            · exact ok_root_2_4_0_b22_b4
            · exact ok_root_2_4_0_b22_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix166)
            · exact ok_root_2_4_0_b22_b6
            · exact ok_root_2_4_0_b22_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix168)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix167)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix167)
            · exact ok_root_2_4_0_b22_b8
            · exact ok_root_2_4_0_b22_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix168)
            · exact ok_root_2_4_0_b22_b10
            · exact ok_root_2_4_0_b22_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix170)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix169)
            · exact ok_root_2_4_0_b22_b12
            · exact ok_root_2_4_0_b22_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix171)
            · exact ok_root_2_4_0_b22_b14
            · exact ok_root_2_4_0_b22_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
            · exact ok_root_2_4_0_b22_b16
            · exact ok_root_2_4_0_b22_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
            · exact ok_root_2_4_0_b22_b18
            · exact ok_root_2_4_0_b22_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix259)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix234)
            · exact ok_root_2_4_0_b22_b20
            · exact ok_root_2_4_0_b22_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix282)
            · exact ok_root_2_4_0_b22_b22
            · exact ok_root_2_4_0_b22_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix311)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix310)
            · exact ok_root_2_4_0_b22_b24
            · exact ok_root_2_4_0_b22_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_2_4_0_b22_b26
            · exact ok_root_2_4_0_b22_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix379)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix367)
            · exact ok_root_2_4_0_b22_b28
            · exact ok_root_2_4_0_b22_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix412)
            · exact ok_root_2_4_0_b22_b30
            · exact ok_root_2_4_0_b22_b31

theorem ok_root_2_4_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_0.r suffix438 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_0.r ([0, 3834166817527942510, 3726405212333522942, 4285431506535878038] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_4_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_0.l suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_4_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_0.r suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_4_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_0.l suffix442 = some suffix444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_0.l ([0, 2382401153709030966] ++ tail) = some tail from by
      intro tail
      rfl) suffix444
  | decide +kernel

theorem ok_root_2_4_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_0.r suffix444 = some suffix444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix444
  | decide +kernel

theorem ok_root_2_4_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_0.l suffix444 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_2_4_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_0.r suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_2_4_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_0.l suffix445 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_0.l ([0, 2651459101408054758, 1884474975330340806, 2911788271269481574, 3200220957174566182, 0, 431833571058565118, 475976240567848958, 0, 1931689106482122646, 2850159466071002198, 2038987487575445502, 3165120181075373406, 3030127108398787862, 2733355554123468398, 13, 1607782705071423158, 1841970074555620958, 2751538285285559234, 2742469736717781994, 671, 1805667963157503998, 3129619828241697926, 2985505151266581646, 1229374543341600766, 2499494683916414334, 1255489508578938878, 2724532643694153614, 2697652444591148894, 3584237065841836030, 0, 1141311355507871742, 13, 6308940729724790, 600941750766153726, 835736118968627198, 14159007793328126, 842688534261002238, 1014700878556450814, 384839311970496510, 536866083876278270, 0, 0, 2263058818503024310, 2290678601540579326, 3146098596553735170, 3209623979814604062, 13, 2478835776674151990, 13, 13, 13, 13, 13, 13, 13, 13, 671, 671, 671, 3539006902486871518, 671, 671, 679, 3483499132988787674, 1380468096994668542, 1516130668627144702, 2776988145661914382, 2831669057267085030, 1694474969228857086, 1677107332110413822, 13, 2884511587017247990, 0, 3228109114876333534, 3218270539591052502, 3263834300942495158, 1, 2102342210947338238, 3246458391985065326, 3102457969730030870, 2317366412158431230, 2363141623318564862, 3574283608328154486, 3520922384341052998, 2868340208990318590, 1, 2921147313875512934, 2975942574689964014, 2570759347010489846, 2785872200461044830, 3227383293239750054] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_2_4_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_0.r suffix537 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_0.r ([0, 4493026934569877502] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_0.v) T1_2 T2_11 T3_2 T4_4 T5_0 suffix81 = some suffix539 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_11 T3_2 T4_4 T5_0 suffix82 = some suffix539
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_2_4_0_b0
            · exact ok_root_2_4_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_2_4_0_b2
            · exact ok_root_2_4_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
            · exact ok_root_2_4_0_b4
            · exact ok_root_2_4_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_2_4_0_b6
            · exact ok_root_2_4_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_2_4_0_b8
            · exact ok_root_2_4_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_2_4_0_b10
            · exact ok_root_2_4_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_2_4_0_b12
            · exact ok_root_2_4_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
            · exact ok_root_2_4_0_b14
            · exact ok_root_2_4_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
            · exact ok_root_2_4_0_b16
            · exact ok_root_2_4_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
            · exact ok_root_2_4_0_b18
            · exact ok_root_2_4_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix161)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
            · exact ok_root_2_4_0_b20
            · exact ok_root_2_4_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix438)
            · exact ok_root_2_4_0_b22
            · exact ok_root_2_4_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix444)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
            · exact ok_root_2_4_0_b24
            · exact ok_root_2_4_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix444)
            · exact ok_root_2_4_0_b26
            · exact ok_root_2_4_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
            · exact ok_root_2_4_0_b28
            · exact ok_root_2_4_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_2_4_0_b30
            · exact ok_root_2_4_0_b31


end MUB6Joint.Seed0Native.Slab02_11
