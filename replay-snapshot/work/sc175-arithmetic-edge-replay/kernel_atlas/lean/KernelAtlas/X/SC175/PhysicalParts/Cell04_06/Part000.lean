import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_6.v).add v.v) T1_4 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 438591552290291414, 6765340180241686, 95754602183393222, 6220661244140522, 1024745160698756390, 295584397124434982, 1532991894541983094, 952379386550254894, 1141065687389698642, 384980100229101842, 753236682794335098, 0, 7100055805942586, 7592074282596954, 7698104399845610, 52143246561598654, 7126684796557266, 6316774769130034, 0, 0, 3000971859931278034, 2830925790392080946, 3816941429851969730, 2344951851503327498, 3263457751493252954, 260032562935142474, 2578216840731054086, 2820226867728846854, 2505736519536889862, 5, 1389433359008003374, 3045144030648913926, 3098491963767257250, 0, 5, 0, 106222900318567846, 7328787938638730, 845244075589237658, 61930156930890346, 5, 0, 21, 7812616231000290] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add v.v) T1_4 T2_6 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add T4_0.v).add v.v) T1_4 T2_6 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix46 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix46 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([0, 1621802974038720142, 2019003348765637894] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.l suffix50 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.l ([0, 231557730958048718, 447185352663236366, 466211009686666478, 501438993485790894, 709053785967689206, 860966419389284350, 420841122806365278, 17, 708561630211865894, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.r suffix61 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.r ([0, 6606585556032806, 6800365974141974, 5691423152095046, 6043601863384558, 42116533203238582, 6422284247678254, 581374185129385982, 140171007023865854, 6343055044910246, 21, 41703533619183102, 6123569406467182, 17, 4518034340904878, 187172636768337006, 7169569709775802, 204403797047377494, 6456725942975894, 1004749484350824446, 0, 791, 739, 739, 739, 791, 739, 791, 739, 791, 791, 891, 739, 791, 791, 791, 791, 739, 739, 739, 739, 791, 739, 739, 739, 891, 739, 891, 739, 791, 791, 791, 739, 527858411174133758, 0, 739, 739, 95327666331877334, 739, 891, 739, 1, 739, 891, 739, 5071033249497086, 739, 891, 739, 806149444099502070, 671085418630762494, 739, 739, 739, 739, 739, 739, 739, 739, 891, 739, 891, 739, 891, 739, 891, 739, 141855526429391826, 6932440379407106, 140949194478190046, 6149292309699806, 792764497713429530, 0, 891, 791, 891, 891, 791, 791, 891, 791, 891, 891, 891, 791, 891, 891, 791, 791, 891, 791, 891, 891, 891, 891, 891, 791, 891, 791, 337889568499933182, 5001625839927038] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.l suffix182 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.l ([1621301443149012646] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.r suffix183 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.r ([1373731141124960254] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.l suffix184 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.l ([1900525752344502102] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.r suffix185 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.r ([0, 1031972521688358910, 658452800423780350, 1882510900651683470, 1783431915292798598, 3377707973165161958, 3278628056436603958, 1022323646040145694, 328769587329048366, 17, 1864496974856760566, 1900904997217779710, 0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 739, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 1909532360574439414, 0, 1531229546427338622, 739, 1, 1, 1, 791, 1, 891, 791, 17, 1954568375256198654, 891, 791, 2900325069820361846, 891, 739, 1783431280136744710, 739, 891, 791, 1, 2936353909713378542, 891, 739, 891, 739, 791, 791, 891, 791, 4049175556129488590, 1743768262910160714, 3422743226670218510, 3715477627893554294, 995390257123704830, 0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 891, 791, 891, 791, 891, 791, 2044640822034812238, 0, 891, 791, 891, 17, 891, 791, 17, 891, 891, 791, 891, 891, 891, 791, 891, 791, 891, 791, 891, 891, 891, 791, 891, 891, 3796543003796999162, 1671794232511249190, 17, 3499304794433575650] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.l suffix320 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.r suffix320 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.r ([0, 17, 2215777436599823862, 3305649534025686030, 17, 2251806491308526726, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.l suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.l ([1130410062397832582] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.r suffix328 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.r ([0, 114543997040458546, 6704059897428570, 122534969049349446, 5850598934903854, 393187018168859530, 6211822218607250, 17, 40538344395726278] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.l suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.r suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.r ([1495201659057380354] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.l suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.l ([2098684480388815850] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.r suffix339 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.r ([0, 1360094261918825534, 689058433197480738, 17, 1999605272773061466, 3323664323193002466] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.l suffix345 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.r suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.l suffix346 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.l ([0, 754960294811270074, 754291380020313446, 2865223492851202970, 1014946167454170878, 5, 726847990899145910, 2477716674766174518, 1041304201713417726, 1106773220373035570, 1106187868474112970, 1525801885368318514, 1416795659272453302, 5, 5, 3050254038672078622, 3572006880836319430] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_1_0_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l ([511924339231161138] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_1_0_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r suffix365 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r ([241822814053595818] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_1_0_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l suffix366 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l ([502274596242717942] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_1_0_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r ([214202652995615870] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_1_0_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l suffix368 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_1_0_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r suffix401 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r ([0, 739, 739, 739, 739, 791, 739, 739, 739, 891, 739, 891, 739, 791, 739, 891, 739, 891, 739, 739, 739, 891, 739, 739, 739, 891, 739, 891, 739, 891, 791, 891, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_1_0_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l suffix434 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l ([0, 891, 891, 501447678488198654, 423, 891, 891, 626778818819399678, 891, 891, 891, 891, 891, 891, 891, 891, 891, 423, 423, 423, 423, 891, 423, 423, 423, 891, 423, 423, 423, 891, 891, 891, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_1_0_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r suffix467 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r ([0, 739, 739, 423, 739, 739, 739, 739, 739, 739, 739, 891, 739, 891, 739, 891, 739, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 739, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_1_0_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l ([484639245365934658] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_1_0_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r ([205565713895651762] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_1_0_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l suffix502 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l ([465868005495012398] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_1_0_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r suffix503 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r ([168832843441503138] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_1_0_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l suffix504 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_1_0_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r suffix537 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r ([0, 891, 891, 891, 891, 891, 791, 891, 791, 891, 891, 891, 891, 891, 791, 891, 891, 891, 891, 891, 891, 891, 791, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l suffix570 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_1_0_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r suffix602 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r ([0, 891, 739, 891, 739, 891, 739, 891, 739, 891, 891, 891, 891, 891, 891, 891, 891, 891, 739, 423, 423, 891, 739, 423, 423, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_1_0_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l ([899730886021347746] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r ([647617371090974994] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_1_0_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l ([863178240976485218] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_1_0_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r ([611108706460891866] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_1_0_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l suffix639 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 9, 9, 423, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_1_0_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r suffix665 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r ([0, 891, 739, 423, 739, 891, 891, 891, 739, 891, 891, 891, 739, 891, 891, 891, 739, 1125790931476280794, 1044699775783400906, 423, 423, 891, 1598775024900748466, 423, 1355580258618529162, 891, 891, 423, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_1_0_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l suffix698 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_1_0_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r suffix730 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_1_0_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l ([899507006715459666] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_1_0_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r ([647415482009253818] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_1_0_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l ([844847638560897586] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_1_0_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r ([583806106334132626] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_1_0_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l suffix767 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_1_0_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r suffix791 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_1_0_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l suffix824 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l ([0, 891, 423, 423, 423, 891, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 423, 423, 423, 891, 423, 423, 423, 891, 891, 5, 423, 891, 891, 891, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_1_0_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r suffix857 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.r suffix363 = some suffix890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.r suffix364 = some suffix890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_1_0_2_b17_b0
            · exact ok_root_1_0_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
            · exact ok_root_1_0_2_b17_b2
            · exact ok_root_1_0_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
            · exact ok_root_1_0_2_b17_b4
            · exact ok_root_1_0_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
            · exact ok_root_1_0_2_b17_b6
            · exact ok_root_1_0_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_1_0_2_b17_b8
            · exact ok_root_1_0_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_1_0_2_b17_b10
            · exact ok_root_1_0_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix537)
            · exact ok_root_1_0_2_b17_b12
            · exact ok_root_1_0_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_1_0_2_b17_b14
            · exact ok_root_1_0_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_1_0_2_b17_b16
            · exact ok_root_1_0_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
            · exact ok_root_1_0_2_b17_b18
            · exact ok_root_1_0_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_1_0_2_b17_b20
            · exact ok_root_1_0_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_1_0_2_b17_b22
            · exact ok_root_1_0_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_1_0_2_b17_b24
            · exact ok_root_1_0_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_1_0_2_b17_b26
            · exact ok_root_1_0_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
            · exact ok_root_1_0_2_b17_b28
            · exact ok_root_1_0_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_1_0_2_b17_b30
            · exact ok_root_1_0_2_b17_b31

theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.l ([3801042747435510998] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.r suffix891 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.r ([0, 762823582232083958, 447694753769504230, 744404563879591574, 1032146911160238078, 0, 423, 423, 423, 739, 423, 739, 1040424482472996862, 739, 423, 739, 419243912234196990, 329207129870614526, 824322008957284350, 739, 17, 1085372775564693422, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1180299764222189566, 483015611505442382, 158954436452941286, 311262953724600254, 986293351080394646, 0, 50089360019447782, 5211796448976758, 17, 320024154868162558, 891, 891, 17, 17, 891, 5062434724978502, 17, 17, 891, 891, 17, 423, 423, 423, 423, 423, 423, 423, 423, 891, 891, 17, 4833538905726974, 891, 891, 17, 423, 17, 1306049345823354534, 1096740865130019918, 835664028255362078, 13, 1078383419403517142, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1478403341791125174, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 826120327598701630, 556089162508270522, 1023706905404251478, 744598077842439486, 0, 423, 423, 423, 423, 423, 423, 17, 423, 423, 17, 423, 423, 423, 423, 423, 423, 423, 423, 5, 423, 423, 3963278891371460902, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1234034684103237598, 968339924312571902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_2.l suffix1108 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_2.l ([0, 2119147695761521798, 2162437213683474430, 2136370961295490010, 2269820562139172350, 9, 3000160180978269414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_1_0_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.l suffix1116 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_1_0_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.r suffix1138 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.r ([0, 791, 739, 791, 739, 791, 791, 791, 791, 791, 791, 791, 739, 791, 791, 791, 791, 891, 791, 891, 739, 891, 791, 891, 791, 891, 791, 891, 739, 791, 791, 891, 791] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_1_0_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.l suffix1171 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.l ([0, 891, 891, 891, 891, 2864296177997667750, 891, 891, 891, 891, 891, 891, 891, 891, 423, 891, 3684496115365113854, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_1_0_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.r suffix1194 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.r ([0, 891, 739, 891, 739, 891, 739, 3008411537897135454, 739, 891, 739, 891, 739, 891, 791, 891, 791, 891, 739, 423, 423, 891, 739, 891, 739, 891, 739, 423, 423, 891, 791, 891, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_1_0_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.l suffix1227 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.l ([3645605808929237482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

theorem ok_root_1_0_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.r suffix1228 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.r ([0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 891, 791, 791, 791, 891, 791, 791] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_1_0_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.l suffix1247 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.l ([4535133196605496862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_1_0_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.r suffix1248 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.r ([0, 3950386122277788210, 791, 3742666171413961586, 3742886090860665562, 791, 891, 791, 891, 791, 791, 3869303685628565858, 891, 791, 3887326922870364746, 3869444465764604370, 4113294437478569922, 3923734046286289114, 891, 791, 891, 891, 791, 3950685301143247010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_1_0_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.l suffix1272 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_1_0_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.r suffix1293 = some suffix1326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.r ([0, 791, 791, 791, 791, 791, 791, 791, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791, 891, 791] ++ tail) = some tail from by
      intro tail
      rfl) suffix1326
  | decide +kernel

theorem ok_root_1_0_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.l suffix1326 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.l ([0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_1_0_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.r suffix1350 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.r ([0, 891, 791, 891, 891, 891, 791, 891, 791, 891, 791, 891, 891, 891, 791, 891, 891, 891, 791, 891, 739, 891, 791, 891, 891, 891, 891, 891, 891, 891, 791, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_1_0_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.l suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.l ([4131300450430421138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_1_0_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.r suffix1384 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.r ([0, 791, 791, 791, 791, 791, 891, 791, 791, 891, 791] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_1_0_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.l suffix1395 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.l ([3976686671873342218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
