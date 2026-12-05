import MUB6Joint.FirstArithmetic.Parts.Slab01_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_1.v).add v.v) T1_1 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2758843915271412950, 2732314657963384038, 2975394104701099502, 2885880681039142134, 2191963016518060906] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3281023127483587998, 2579384578045181950, 2966385621562187502, 2768662644671806622, 3056766692773338090] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix10 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 17, 1751896198150629842, 1634802574099303114, 0, 2660459108565523074, 3201430645037341482] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_1.v).add T3_3.v).add v.v) T1_1 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix18 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([1133024748234153470] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix19 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 1678795932469855862] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix21 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 0, 3871390137417166854] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix24 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([2102810439031230990, 2912697073011597318, 3353653677552148486, 4132688004612845574] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix28 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([1, 0, 2130199437827454058, 0, 3620662056341991430, 4608968623002580738] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_1 T2_1 T3_3 T4_9 v

theorem ok_root_3_9_0 : run_root_3_9 T5_0 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix34 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_8 ([909470597910601734] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_3_9_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_9.l suffix36 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_9.l ([873695606716409282] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_3_9_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_9.r suffix37 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_9.r ([0, 17, 13, 1427637617174628178, 756601586740438962, 1107881898004850770, 17, 17, 17, 17, 1436644988437350258, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_3_9_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_9.l suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_9.l ([306241993973942274] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_3_9_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_9.r suffix50 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_9.r ([0, 17, 13, 432342388118497434, 783622630764038490, 126097630964058482, 450356198661704306, 17, 1400615813922007466, 792630607298545634, 0, 17, 13, 17, 13, 17, 1134903736194681034, 17, 891709245033064938, 17, 17, 17, 17, 17, 17, 17, 1098874948050430338, 17, 13, 17, 13, 17, 17, 17, 17, 495393058030618850, 873694898574363106, 13, 1616788502016157682, 1373594002591283642] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_3_9_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_9.l suffix90 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_9.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_3_9_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_9.r suffix91 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_9.r ([0, 603479500116452930, 945752620674197170, 720573073240437662, 1, 1, 0, 1, 1436645327241094746, 17, 1238486875156236034, 1, 1, 1134904375725966794, 17, 17, 1373594975545812626, 1292530474252404050, 1, 1382601968843441818, 1, 17, 1, 1364587094339339522, 1914026708246864654] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_3_9_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.r T4_9.r T5_9.l suffix116 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.l T3_3.r T4_9.r T5_9.l ([8864042074916306] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_3_9_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.r T4_9.r T5_9.r suffix117 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.l T3_3.r T4_9.r T5_9.r ([0, 144112312723736434, 0, 468371339479697426, 13, 9, 13, 441349690125780890, 8810586668787962, 594472249196087218, 828659094753175626, 234184262178662554, 441349419877812618, 405321348314539682, 603479448375551762, 8925459629197202, 27018627914393690, 711565745135822698, 13, 9, 612485999769028986, 783623296199124618, 9, 9, 8775132166449546, 8696469639923090, 7896283392403434, 549436545340597874, 0, 738587531660535626, 981781619405252562, 414328350243604522, 639507962270009594, 576458228543211058, 783623570791843458, 135105508404586250, 270213188038346666, 17, 1166429332867360602, 603479637580040114, 873695280214698098, 756602308026615226, 999796490218710506, 351278393496864378, 55, 855681044780132082, 1152918276538828682, 531421846233614314, 819651762907556058, 1, 972774660811441634, 9, 459364226644059946, 17, 1346573206435538674, 17, 1080860700108032058, 1202458404890207522, 486386356757759450, 765609215961204266, 99076625980663746, 0, 8995596713027898, 153119100055030434, 9, 9, 8564708774668610, 9, 225177286513379530, 432342440085072418, 8784190817188918, 8820207462131618, 8793553230317738, 8063667221351026, 9, 9, 9, 648514960675146330, 9, 8881343162329186, 0, 1, 495393667095245954, 8758866437858738, 8679590040618434, 1, 7959100972196766, 747595409294103486, 8978914683266234, 8961313999610954, 8117812831642014, 1, 8776330320102466, 135106204835258862, 0, 7923272782006178, 9, 8372087897106002, 8029092244809386, 9, 7137161046549610, 9, 9, 819651308186740418, 9, 1490688142257161386, 900716411961095954, 1786994350201593862, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_3_9_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.l T4_9.l T5_9.l suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_3_9_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.l T4_9.l T5_9.r suffix226 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.l T4_9.l T5_9.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_3_9_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.l T4_9.r T5_9.l suffix229 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.l T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_3_9_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.l T4_9.r T5_9.r suffix229 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.l T4_9.r T5_9.r ([0, 17, 1643810807862691778, 5, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_3_9_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.r T4_9.l T5_9.l suffix234 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_3_9_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.r T4_9.l T5_9.r suffix234 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.r T4_9.l T5_9.r ([0, 1823955256269612058] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_3_9_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.r T4_9.r T5_9.l suffix236 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.l T2_1.r T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_3_9_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.r T4_9.r T5_9.r suffix236 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.l T2_1.r T3_3.r T4_9.r T5_9.r ([0, 1035825588471874882, 0, 17, 17, 17, 1152918603039746018, 1, 1238487416372348218, 594472902131533266, 55, 17, 17, 17, 17, 1535725163443201122, 17, 1274516540252751066, 17, 17, 17, 1, 1, 1184444247535674586, 17, 17, 1, 1832963006185071294, 621494500565935802, 0, 17, 783623374194854306, 5, 72055483398981346, 144112906073860034, 8125540997577306, 5, 693552550431520314, 5, 1125896697386932690, 378300096548353730, 9, 2011827522051773858, 0, 1, 1, 342272010369966750, 1, 873679710992064518, 1, 1, 674518738317996534, 2319351782751593318, 5, 2633522688015613958, 2731577905208365518, 2562545485022962046, 2507455838893905250, 1, 2893258019767374230] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_3_9_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.l T4_9.l T5_9.l suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_3_9_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.l T4_9.l T5_9.r suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_3_9_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.l T4_9.r T5_9.l suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.l T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_3_9_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.l T4_9.r T5_9.r suffix296 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.l T4_9.r T5_9.r ([2759980902096254642] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_3_9_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.r T4_9.l T5_9.l suffix297 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_3_9_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.r T4_9.l T5_9.r suffix297 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_3_9_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.r T4_9.r T5_9.l suffix297 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.l T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_3_9_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.r T4_9.r T5_9.r suffix297 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.l T3_3.r T4_9.r T5_9.r ([2840162921090891886] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.l T4_9.l T5_9.l suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.l T4_9.l T5_9.r suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.l T4_9.r T5_9.l suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.l T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.l T4_9.r T5_9.r suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.l T4_9.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.r T4_9.l T5_9.l suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.r T4_9.l T5_9.r suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.r T4_9.r T5_9.l suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_1.r T2_1.r T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_3_9_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.r T4_9.r T5_9.r suffix298 = some suffix299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_1.r T2_1.r T3_3.r T4_9.r T5_9.r ([3951858339831173126] ++ tail) = some tail from by
      intro tail
      rfl) suffix299
  | decide +kernel

theorem ok_root_3_9_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_9.v) T1_1 T2_1 T3_3 T4_9 T5_9 suffix35 = some suffix299 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_1 T3_3 T4_9 T5_9 suffix36 = some suffix299
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix226)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix90)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix49)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix37)
            · exact ok_root_3_9_9_b0
            · exact ok_root_3_9_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
            · exact ok_root_3_9_9_b2
            · exact ok_root_3_9_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix116)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
            · exact ok_root_3_9_9_b4
            · exact ok_root_3_9_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix117)
            · exact ok_root_3_9_9_b6
            · exact ok_root_3_9_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix234)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix229)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix226)
            · exact ok_root_3_9_9_b8
            · exact ok_root_3_9_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix229)
            · exact ok_root_3_9_9_b10
            · exact ok_root_3_9_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix236)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix234)
            · exact ok_root_3_9_9_b12
            · exact ok_root_3_9_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix236)
            · exact ok_root_3_9_9_b14
            · exact ok_root_3_9_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
            · exact ok_root_3_9_9_b16
            · exact ok_root_3_9_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
            · exact ok_root_3_9_9_b18
            · exact ok_root_3_9_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
            · exact ok_root_3_9_9_b20
            · exact ok_root_3_9_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
            · exact ok_root_3_9_9_b22
            · exact ok_root_3_9_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_3_9_9_b24
            · exact ok_root_3_9_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_3_9_9_b26
            · exact ok_root_3_9_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_3_9_9_b28
            · exact ok_root_3_9_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_3_9_9_b30
            · exact ok_root_3_9_9_b31

theorem ok_root_3_9_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_10.l suffix300 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_10.l ([0, 13, 1959061935117355082, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_3_9_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_10.r suffix304 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.l T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_3_9_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_10.l suffix304 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_10.l ([0, 13, 13, 1796932031324637650, 13, 1652649546512288698, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_3_9_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_10.r suffix313 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.l T4_9.r T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_3_9_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_10.l suffix314 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_10.l ([0, 1526716147719927658, 13, 1607385589366125374, 3416086176841332074, 2247292959126156490, 0, 1706861064197441210, 13, 1562745726045022082, 13, 1670832550529078650, 2076156224632804794, 1463666856260818450, 2022112732969629314, 1814947584002672210, 2184242474030974650, 1715868263586195202, 2229278187046340514, 1787926269597439242, 2184242787379303738, 1643811004430148994, 2220271344039376330, 13, 13, 1715868306649384290, 13, 1941048111915525778, 13, 1914026879102182562, 2697652676991243466, 3318462437169239866, 2436075077385392134, 4564249750378902038, 13, 3048932710336561902, 13, 3389637704553504774, 4608819817060614686] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_3_9_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_10.r suffix353 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_1.l T2_1.l T3_3.r T4_9.l T5_10.r ([4608528338158098302] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_3_9_10_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l suffix355 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 63, 13, 343, 13, 13, 13, 13, 13, 585463620874504698, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_3_9_10_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r suffix373 = some suffix374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix374
  | decide +kernel

theorem ok_root_3_9_10_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l suffix374 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l ([746748722773371786] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_3_9_10_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r suffix375 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_3_9_10_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l suffix376 = some suffix393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l ([0, 5, 7939816929700018, 13, 1591882679068914422, 1445238204109157850, 1006155084758422646, 898476929688156866, 5, 5, 6881477139764306, 1513216599752136058, 882702384931206054, 2543605807778190410, 8177041659389474, 2685306470754756962, 2774224220470060402] ++ tail) = some tail from by
      intro tail
      rfl) suffix393
  | decide +kernel

theorem ok_root_3_9_10_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r suffix393 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r ([0, 13, 13, 13, 3152526296360585250, 5, 13, 13, 3580368183760095170] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_3_9_10_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.l suffix402 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.l ([0, 7082705533463082, 1487161120913976438, 9, 9, 1801446890254780706, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_3_9_10_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.r suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.r ([2918338231615556250] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_3_9_10_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.l suffix412 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.l ([0, 1364587136651110562, 13, 1044831263046830706, 13, 63, 63, 55, 63, 343, 2310342491085621578, 55, 2444887255955385266, 55, 63, 55, 55, 13, 13, 13, 13, 2831559108898775258, 13, 343, 63, 1887004633338267578, 13, 1796932151952304626, 13, 3331833153838104582, 63, 55, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_3_9_10_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.r suffix445 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3908046960202533074, 13, 63, 13, 13, 13, 13, 13, 4609812507884996690, 13, 4608405572420831954, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_3_9_10_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.l suffix468 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.l ([0, 495391645665324430, 13, 287548859193057278, 13, 8414312638352422, 1821794018477866766, 295532426141834662, 1920056101651857062, 927737390230781214, 2552107232955874862, 962781360815087358, 2524250428045008702, 55, 55, 853724028245171438, 2487202147926654462, 1264917766776708414, 13, 9, 863460233774431286, 2937851243567529438, 9, 1769312129158208854, 3344028284269895134, 1966235521038425486, 3154191692244983294, 55, 3734483160608586950, 9, 3261315645924498646] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_3_9_10_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.r suffix499 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 4607468394520936318, 13, 3814738970982489806, 13, 13, 13, 13, 4607425118262934710, 13, 4192856866423938374, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_3_9_10_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.l T5_10.l.l suffix518 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.l T5_10.l.l ([0, 63, 63, 55, 63, 593805214805307398, 2083005581865513110, 6961187391771110, 63, 55, 63, 55, 55, 1255544243485184006, 2587303521887563782, 691315280368922630, 63, 2317472409943650310, 3255359652958826710, 343, 63, 1, 3109052146850918406, 1172390822925869062, 2019029821945471382, 343, 63, 55, 63, 3442239689328717830, 2081959806505467910, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_3_9_10_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.l T5_10.l.r suffix550 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.l T5_10.l.r ([0, 63, 4608313538537859242, 63, 4589173447503784674, 4229106808716784118, 5, 63, 3814555484172650594, 63, 4608353657776785322, 63, 4607329085861620146, 4607453707451879606, 4607329987025651050, 63, 63, 4608696031497782810, 13, 3081948692634297962, 13, 4607250702458180318, 4607224047882167850, 2684998985122313122, 3994699435050125346, 4438011566636904978, 4608103124297721714, 63, 4607302835281340714, 4607418240433046166, 4607303539086362018, 63, 4093778858730055586] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_3_9_10_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.r T5_10.l.l suffix583 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.r T5_10.l.l ([0, 55, 63, 9, 1973198784272686102, 293880929613538890, 67, 9, 2089677455417944530, 55, 55, 1050836698982570554, 2468313586134006618, 861022685216130234, 67, 9, 2467980004321011978, 9, 343, 9, 9, 2873303695747467194, 55, 343, 9, 3206569656266005146, 2189038882515207370, 347, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_3_9_10_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.r T5_10.l.r suffix612 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.l T2_1.l.r T3_3.r.r T4_9.r.r T5_10.l.r ([0, 63, 3931648327675161466, 3080468308111031390, 3607389352383056874, 347, 3490296354353883506, 2882310637111060994, 17, 63, 4102785431237814962, 3368698984725781362, 3769519187975715650, 63, 63, 3089476383078091122, 3440756939021420978, 3805547684565248698, 13, 3472281527080868706, 13, 2176114522764441214, 3697461911476562210, 9, 17, 63, 4201864709006346770, 3670440193993538202, 3931648834657032866, 63, 3796541283616909490, 3395721097542576410, 3625404497956981090] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_3_9_10_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_3_9_10_b6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_3_9_10_b6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_3_9_10_b6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r suffix647 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_3_9_10_b6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l ([2704420449637470702] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_3_9_10_b6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_3_9_10_b6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.l suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_3_9_10_b6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.r suffix650 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.l T3_3.r.r T4_9.r.r T5_10.l.r ([3796539995995310266] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_3_9_10_b6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.l suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.l ([3084090540876940730] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_3_9_10_b6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.r suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.l T5_10.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_3_9_10_b6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.l suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_1.l.r T2_1.l.r T3_3.r.l T4_9.r.r T5_10.l.l ([3082960579133520114] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_01
